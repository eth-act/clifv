import FV.E2E.Statement

namespace E2E.MixedSpill

private abbrev Constants := Std.HashMap Clif.ValueId Clif.Val

private def readConst (known : Constants) (x : Clif.ValueId) (ty : Clif.Ty) :
    Option (BitVec ty.width) :=
  known[x]?.bind (·.as? ty)

private inductive Computes (known : Constants) : Clif.Inst → Clif.Val → Prop where
  | literal {ty bits} (integer : ty.isInt = true) :
      Computes known (.iconst ty bits) ⟨ty, bits⟩
  | add {ty lhs rhs a b} (integer : ty.isInt = true)
      (left : readConst known lhs ty = some a) (right : readConst known rhs ty = some b) :
      Computes known (.binary .iadd ty lhs rhs) ⟨ty, a + b⟩

private def compute (known : Constants) : (inst : Clif.Inst) → Option {v // Computes known inst v}
  | .iconst ty bits =>
    if h : ty.isInt then some ⟨⟨ty, bits⟩, .literal h⟩ else none
  | .binary .iadd ty lhs rhs =>
    if h : ty.isInt then
      match hl : readConst known lhs ty, hr : readConst known rhs ty with
      | some a, some b => some ⟨⟨ty, a + b⟩, .add h hl hr⟩
      | _, _ => none
    else none
  | _ => none

private inductive Script (arg ret : Clif.ValueId) :
    Constants → List Clif.Stmt → BitVec 64 → Prop where
  | done {known result} (get : readConst known ret .i64 = some result) :
      Script arg ret known [] result
  | bind {known body dst inst v result} (fresh : dst ≠ arg) (unbound : known[dst]? = none)
      (value : Computes known inst v) (tail : Script arg ret (known.insert dst v) body result) :
      Script arg ret known (⟨[dst], inst⟩ :: body) result

private def recognize (arg ret : Clif.ValueId) (known : Constants) :
    (body : List Clif.Stmt) → Option {result // Script arg ret known body result}
  | [] =>
    match h : readConst known ret .i64 with
    | some result => some ⟨result, .done h⟩
    | none => none
  | ⟨[dst], inst⟩ :: rest => do
    if h : dst ≠ arg ∧ known[dst]? = none then
      let ⟨v, value⟩ ← compute known inst
      let ⟨result, tail⟩ ← recognize arg ret (known.insert dst v) rest
      return ⟨result, .bind h.1 h.2 value tail⟩
    else none
  | _ => none

structure Source (f : Clif.Function) where
  result : BitVec 64
  private script : ∃ (b : Clif.Block) (arg ret : Clif.ValueId),
    f.blocks = [b] ∧ b.params = [(arg, .i8)] ∧ b.term = .ret [arg, ret] ∧
    f.sig.params = [{ ty := .i8 }] ∧ f.sig.returns = [{ ty := .i8 }, { ty := .i64 }] ∧
    Script arg ret {} b.body result

/-- Check a single leaf block that returns its original argument and an integer constant
computed by the block. Explicit slots may be declared but no instruction can access them. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(arg, .i8)] := b.params | none
  let .ret [_, ret] := b.term | none
  if h : f.blocks = [b] ∧ b.params = [(arg, .i8)] ∧ b.term = .ret [arg, ret] ∧
      f.sig.params = [{ ty := .i8 }] ∧ f.sig.returns = [{ ty := .i8 }, { ty := .i64 }] then
    let ⟨result, script⟩ ← recognize arg ret {} b.body
    let ⟨hb, hp, ht, ha, hr⟩ := h
    return ⟨result, b, arg, ret, hb, hp, ht, ha, hr, script⟩
  else none

private def Holds (known : Constants) (regs : Clif.Regs) : Prop :=
  ∀ x v, known[x]? = some v → regs x = some v

private theorem Holds.insert {known regs} (h : Holds known regs) (dst : Clif.ValueId) (v : Clif.Val) :
    Holds (known.insert dst v) (regs.set dst v) := by
  intro x z hx
  by_cases e : x = dst
  · subst x; simpa using hx
  · rw [Clif.Regs.set_other _ _ e]
    exact h _ _ (by simpa [Std.HashMap.getElem?_insert, Ne.symm e] using hx)

private theorem Holds.read {known regs} (h : Holds known regs)
    {x : Clif.ValueId} {ty : Clif.Ty} {bits : BitVec ty.width}
    (get : readConst known x ty = some bits) : regs x = some ⟨ty, bits⟩ := by
  simp only [readConst, Option.bind_eq_some_iff] at get
  obtain ⟨⟨tag, v⟩, hv, hty⟩ := get
  by_cases eq : tag = ty
  · subst tag
    simp at hty
    subst v
    exact h _ _ hv
  · simp [Clif.Val.as?, eq] at hty

private def write (s : Clif.State) (rest : List Clif.Stmt) (dst : Clif.ValueId) (v : Clif.Val) :
    Clif.State :=
  { s with frame := { s.frame with regs := s.frame.regs.set dst v, body := rest } }

private theorem Computes.step {env p s known dst inst v tail}
    (value : Computes known inst v) (hb : s.frame.body = ⟨[dst], inst⟩ :: tail)
    (holds : Holds known s.frame.regs) : Clif.step env p s = .next (write s tail dst v) := by
  cases value with
  | literal => simp [Clif.step, hb, Clif.evalInst, Clif.continueWith, write, pure]
  | add _ hl hr =>
    simp [Clif.step, hb, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, holds.read hl,
      holds.read hr, Clif.BinaryOp.isShift, Clif.Sem.binary, Clif.Sem.iadd, Clif.continueWith,
      write, bind, Clif.Res.bind]

private theorem step_ret {env p s arg ret x result} (hb : s.frame.body = [])
    (ht : s.frame.term = .ret [arg, ret]) (ha : s.frame.regs arg = some ⟨.i8, x⟩)
    (hv : s.frame.regs ret = some ⟨.i64, result⟩)
    (hr : Clif.AbiParam.tys s.frame.func.sig.returns = [.i8, .i64]) (hc : s.callers = []) :
    Clif.step env p s =
      .done [⟨.i8, x⟩, ⟨.i64, result⟩] (s.mem.free (s.frame.slots.map (·.2))).leave := by
  simp [Clif.step, hb, ht, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get, ha, hv, bind,
    Clif.Res.bind, Clif.returnValues, Clif.checkTys, hr, hc]

private theorem Script.run {arg ret known body result} (script : Script arg ret known body result)
    {env p s fuel x} (hb : s.frame.body = body) (ht : s.frame.term = .ret [arg, ret])
    (hr : Clif.AbiParam.tys s.frame.func.sig.returns = [.i8, .i64]) (hc : s.callers = [])
    (ha : s.frame.regs arg = some ⟨.i8, x⟩) (holds : Holds known s.frame.regs) :
    Clif.runLoop env p fuel s = if s.frame.body.length < fuel then
      .returned [⟨.i8, x⟩, ⟨.i64, result⟩] (s.mem.free (s.frame.slots.map (·.2))).leave
    else .outOfFuel := by
  induction script generalizing s fuel with
  | done get =>
    cases fuel with
    | zero => simp
    | succ fuel =>
      rw [Clif.runLoop_succ, step_ret hb ht ha (holds.read get) hr hc]
      simp [hb]
  | @bind known body dst inst v result fresh _ value tail ih =>
    cases fuel with
    | zero => simp
    | succ fuel =>
      rw [Clif.runLoop_succ, value.step hb holds]
      let u := write s body dst v
      have hau : u.frame.regs arg = some ⟨.i8, x⟩ :=
        (Clif.Regs.set_other _ _ (Ne.symm fresh)).trans ha
      simpa [u, write, hb] using ih (s := u) (fuel := fuel) rfl ht hr hc hau (holds.insert dst v)

/-- With enough fuel the original CLIF returns the argument unchanged and the checked
constant. The statements leave memory alone; the original return still frees every frame slot. -/
theorem Source.run {f : Clif.Function} (q : Source f) {arg : BitVec 8} {s : Clif.State}
    (entry : ClifEntry f [⟨.i8, arg⟩] s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p fuel s = if s.frame.body.length < fuel then
      .returned [⟨.i8, arg⟩, ⟨.i64, q.result⟩] (s.mem.free (s.frame.slots.map (·.2))).leave
    else .outOfFuel := by
  obtain ⟨b, x, ret, hb, hp, ht, _, hr, script⟩ := q.script
  obtain ⟨b', hb', body, term, _, regs⟩ := entry.entry
  have eq : b' = b := by simpa [Clif.Function.entry?, hb] using hb'.symm
  subst b'
  rw [hp] at regs
  have harg : s.frame.regs x = some ⟨.i8, arg⟩ := by
    rw [← Option.some.inj regs]
    simp
  have hret : Clif.AbiParam.tys s.frame.func.sig.returns = [.i8, .i64] := by
    rw [entry.func, hr]; rfl
  exact script.run body (term.trans ht) hret entry.callers harg (by simp [Holds])

/-- One step per original statement, then the return. -/
theorem Source.returns {f : Clif.Function} (q : Source f) {arg : BitVec 8} {s : Clif.State}
    (entry : ClifEntry f [⟨.i8, arg⟩] s) (env : Clif.Env) (p : Clif.Program) :
    Clif.runLoop env p (s.frame.body.length + 1) s =
      .returned [⟨.i8, arg⟩, ⟨.i64, q.result⟩] (s.mem.free (s.frame.slots.map (·.2))).leave := by
  simpa using q.run entry env p (s.frame.body.length + 1)

end E2E.MixedSpill
