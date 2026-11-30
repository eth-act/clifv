import FV.E2E.HalfwordPlan
import FV.E2E.Statement

namespace E2E.HalfwordPlan

abbrev Id := Clif.ValueId

/-- The checked loads are ordinary little-endian, potentially trapping CLIF loads. -/
def flags : Clif.MemFlags := {}

private def extend (signed : Bool) : Clif.ExtendOp := if signed then .sextend else .uextend

private def extendStmt (signed : Bool) (ty : Clif.Ty) (dst src : Id) : Clif.Stmt :=
  ⟨[dst], .extend (extend signed) ty src⟩

private def addStmt (ty : Clif.Ty) (dst lhs rhs : Id) : Clif.Stmt :=
  ⟨[dst], .binary .iadd ty lhs rhs⟩

private def baseAdd (swapped : Bool) (dst base ext : Id) : Clif.Stmt :=
  if swapped then addStmt .i64 dst ext base else addStmt .i64 dst base ext

private def loadStmt (dst ptr : Id) (off : Int) : Clif.Stmt :=
  ⟨[dst], .load .load .i16 flags ptr off⟩

private inductive Binding where
  | raw (index : Nat)
  | sum (expr : Sum)

/-- A checked SSA suffix. The read cursor counts only loads, so a pure instruction
between loads cannot affect their order or which memory result its operands use. -/
private inductive Script (ptr ret : Id) : List Int → Nat → List (Id × Binding) →
    List Clif.Stmt → Sum → Type where
  | done {i known result} (hr : known.lookup ret = some (.sum result)) :
      Script ptr ret [] i known [] result
  | load {offsets i known body result off} (dst : Id) (fresh : dst ≠ ptr)
      (tail : Script ptr ret offsets (i + 1) ((dst, .raw i) :: known) body result) :
      Script ptr ret (off :: offsets) i known (loadStmt dst ptr off :: body) result
  | sext {offsets i known body result src atIndex} (dst : Id) (fresh : dst ≠ ptr)
      (get : known.lookup src = some (.raw atIndex))
      (tail : Script ptr ret offsets i ((dst, .sum (.read atIndex)) :: known) body result) :
      Script ptr ret offsets i known (extendStmt true .i32 dst src :: body) result
  | add {offsets i known body result lhs rhs a b} (dst : Id) (fresh : dst ≠ ptr)
      (getL : known.lookup lhs = some (.sum a)) (getR : known.lookup rhs = some (.sum b))
      (tail : Script ptr ret offsets i ((dst, .sum (.add a b)) :: known) body result) :
      Script ptr ret offsets i known (addStmt .i32 dst lhs rhs :: body) result

private def recognize (ptr ret : Id) (i : Nat) (known : List (Id × Binding)) :
    (body : List Clif.Stmt) → Option (Σ offsets : List Int, Σ result : Sum,
      Script ptr ret offsets i known body result)
  | [] => do
    match h : known.lookup ret with
    | some (.sum result) => return ⟨[], result, .done h⟩
    | _ => none
  | ⟨[dst], .load .load .i16 fs addr off⟩ :: rest => do
    if h : dst ≠ ptr ∧ addr = ptr ∧ fs = flags then
      let ⟨offsets, result, tail⟩ ← recognize ptr ret (i + 1) ((dst, .raw i) :: known) rest
      return ⟨off :: offsets, result, by
        obtain ⟨fresh, hp, hf⟩ := h
        subst addr; subst fs
        exact .load dst fresh tail⟩
    else none
  | ⟨[dst], .extend .sextend .i32 src⟩ :: rest => do
    if h : dst ≠ ptr then
      match hg : known.lookup src with
      | some (.raw atIndex) =>
        let ⟨offsets, result, tail⟩ ← recognize ptr ret i ((dst, .sum (.read atIndex)) :: known) rest
        return ⟨offsets, result, .sext dst h hg tail⟩
      | _ => none
    else none
  | ⟨[dst], .binary .iadd .i32 lhs rhs⟩ :: rest => do
    if h : dst ≠ ptr then
      match hl : known.lookup lhs, hr : known.lookup rhs with
      | some (.sum a), some (.sum b) =>
        let ⟨offsets, result, tail⟩ ← recognize ptr ret i ((dst, .sum (.add a b)) :: known) rest
        return ⟨offsets, result, .add dst h hl hr tail⟩
      | _, _ => none
    else none
  | _ => none

structure Source (f : Clif.Function) where
  plan : Plan
  block : Clif.Block
  base : Id
  index : Id
  ext : Id
  ptr : Id
  ret : Id
  swapped : Bool
  rest : List Clif.Stmt
  blocks : f.blocks = [block]
  slots : f.slots = []
  sigArgs : f.sig.params = [{ ty := .i64 }, { ty := .i32 }]
  sigRet : f.sig.returns = [{ ty := .i32 }]
  params : block.params = [(base, .i64), (index, .i32)]
  body : block.body = extendStmt plan.signedIndex .i64 ext index :: baseAdd swapped ptr base ext :: rest
  term : block.term = .ret [ret]
  distinct : (base :: index :: ext :: ptr :: rest.flatMap (·.results)).Nodup
  script : Script ptr ret plan.offsets 0 [] rest plan.result

/-- Recognize a leaf from its CLIF dataflow, not its name or allocation. The only
accepted memory effects are the original plain i16 loads, in statement order. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(base, .i64), (index, .i32)] := b.params | none
  let .ret [ret] := b.term | none
  let ⟨[e], .extend op .i64 _⟩ :: ⟨[ptr], .binary .iadd .i64 lhs _⟩ :: rest := b.body | none
  let signed := match op with | .sextend => true | .uextend => false
  let swapped := lhs == e
  let ⟨offsets, result, script⟩ ← recognize ptr ret 0 [] rest
  if h : f.blocks = [b] ∧ f.slots = [] ∧ f.sig.params = [{ ty := .i64 }, { ty := .i32 }] ∧
      f.sig.returns = [{ ty := .i32 }] ∧ b.params = [(base, .i64), (index, .i32)] ∧
      b.body = extendStmt signed .i64 e index :: baseAdd swapped ptr base e :: rest ∧
      b.term = .ret [ret] ∧ (base :: index :: e :: ptr :: rest.flatMap (·.results)).Nodup then
    let ⟨hb, hs, ha, hr, hp, hc, ht, hd⟩ := h
    some ⟨⟨signed, offsets, result⟩, b, base, index, e, ptr, ret, swapped, rest,
      hb, hs, ha, hr, hp, hc, ht, hd, script⟩
  else none

private def readAt (mem : Clif.Mem) (ptr : BitVec 64) (off : Int) : Clif.Res (BitVec 16) :=
  mem.load flags (ptr + BitVec.ofInt 64 off).toNat 2 16

/-- Read both bytes of each original access at the plan addresses, in program order. -/
def Source.readAll (plan : Plan) (base : BitVec 64) (index : BitVec 32) (mem : Clif.Mem) :
    Clif.Res (List (BitVec 16)) :=
  plan.offsets.mapM fun off => mem.load flags (plan.address base index off).toNat 2 16

/-- A return uses exactly the successful reads. A trap or stuck run reports the
first failed read, and thus cannot skip a prior failing access. -/
def Source.OutcomeAt (plan : Plan) (base : BitVec 64) (index : BitVec 32) (mem : Clif.Mem) :
    Clif.Outcome → Prop
  | .returned vals post => ∃ reads, readAll plan base index mem = .ok reads ∧
      vals = [⟨.i32, plan.result.eval reads⟩] ∧ post = mem.leave
  | .trapped c => readAll plan base index mem = .trap c
  | .stuck msg => readAll plan base index mem = .stuck msg
  | .outOfFuel => True

private def write (s : Clif.State) (rest : List Clif.Stmt) (dst : Id) (v : Clif.Val) : Clif.State :=
  { s with frame := { s.frame with regs := s.frame.regs.set dst v, body := rest } }

private theorem offset_address (x : BitVec 64) (d : Int) :
    Clif.effAddr ⟨.i64, x⟩ d = (x + BitVec.ofInt 64 d).toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, Clif.effAddr]
  change ((↑x.toNat + d) % (2 ^ 64 : Int)).toNat = _
  omega

private theorem step_load {env p s dst ptr a off tail} (hb : s.frame.body = loadStmt dst ptr off :: tail)
    (hp : s.frame.regs ptr = some ⟨.i64, a⟩) :
    Clif.step env p s = Clif.StepResult.ofRes (readAt s.mem a off) (fun v => .next (write s tail dst ⟨.i16, v⟩)) := by
  simp only [Clif.step, hb, loadStmt, Clif.evalInst, Clif.Frame.get, hp, Clif.Res.ofOption_some,
    Clif.Res.ok_bind, Clif.LoadOp.size, Clif.LoadOp.signed, Clif.Ty.bytes, Clif.Ty.width, offset_address]
  change Clif.StepResult.ofRes (readAt s.mem a off >>= fun raw =>
    .ok (([⟨.i16, raw.zeroExtend 16⟩] : List Clif.Val), s.mem)) _ = _
  cases readAt s.mem a off <;> simp [Clif.continueWith, write]

private theorem step_add {env p s dst lhs rhs tail} {ty : Clif.Ty} {a b : BitVec ty.width}
    (hb : s.frame.body = addStmt ty dst lhs rhs :: tail)
    (hl : s.frame.regs lhs = some ⟨ty, a⟩) (hr : s.frame.regs rhs = some ⟨ty, b⟩) :
    Clif.step env p s = .next (write s tail dst ⟨ty, a + b⟩) := by
  simp [Clif.step, hb, addStmt, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, hl, hr, Clif.Val.as?,
    Clif.BinaryOp.isShift, Clif.Sem.binary, Clif.Sem.iadd, Clif.continueWith, write, bind, Clif.Res.bind]

private def extendBits (signed : Bool) (width : Nat) {n : Nat} (x : BitVec n) : BitVec width :=
  if signed then x.signExtend width else x.zeroExtend width

private theorem step_extend {env p s dst src tail signed} {srcTy dstTy : Clif.Ty} {value : BitVec srcTy.width}
    (wider : srcTy.width < dstTy.width) (hb : s.frame.body = extendStmt signed dstTy dst src :: tail)
    (hv : s.frame.regs src = some ⟨srcTy, value⟩) :
    Clif.step env p s = .next (write s tail dst ⟨dstTy, extendBits signed dstTy.width value⟩) := by
  cases signed <;>
    simp [Clif.step, hb, extendStmt, extend, Clif.evalInst, Clif.Frame.get, hv, wider,
      extendBits, Clif.Sem.uextend, Clif.Sem.sextend, Clif.continueWith, write, bind, Clif.Res.bind]

private theorem step_ret {env p s dst x} (hb : s.frame.body = []) (ht : s.frame.term = .ret [dst])
    (hv : s.frame.regs dst = some ⟨.i32, x⟩) (hr : Clif.AbiParam.tys s.frame.func.sig.returns = [.i32])
    (hc : s.callers = []) (hs : s.frame.slots = []) :
    Clif.step env p s = .done [⟨.i32, x⟩] s.mem.leave := by
  have hfree : s.mem.free [] = s.mem := by cases s.mem; simp [Clif.Mem.free]
  simp [Clif.step, hb, ht, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get, hv, bind, Clif.Res.bind,
    Clif.returnValues, Clif.checkTys, hr, hc, hs, hfree]

private def Binding.eval (samples : List (BitVec 16)) : Binding → Clif.Val
  | .raw i => ⟨.i16, samples[i]?.getD 0⟩
  | .sum expr => ⟨.i32, expr.eval samples⟩

private def Holds (samples : List (BitVec 16)) (known : List (Id × Binding)) (r : Clif.Regs) : Prop :=
  ∀ x e, known.lookup x = some e → r x = some (e.eval samples)

private theorem Holds.push {samples known r} (h : Holds samples known r) (dst : Id) (e : Binding) :
    Holds samples ((dst, e) :: known) (r.set dst (e.eval samples)) := by
  intro x v hx
  by_cases he : x = dst
  · subst x
    have hv : e = v := by simpa [List.lookup_cons] using hx
    subst v
    exact Clif.Regs.set_same ..
  · rw [Clif.Regs.set_other _ _ he]
    have he' : (x == dst) = false := by simp [he]
    exact h x v (by simpa [List.lookup_cons, he'] using hx)

/-- Total bookkeeping for the register invariant: `samples_of_ok` shows that on
return every sample is the value of a successful read. -/
private def sample (r : Clif.Res (BitVec 16)) : BitVec 16 :=
  match r with | .ok x => x | _ => 0

private theorem samples_of_ok (read : Int → Clif.Res (BitVec 16)) {offs : List Int} {xs : List (BitVec 16)}
    (h : offs.mapM read = .ok xs) : offs.map (fun o => sample (read o)) = xs := by
  induction offs generalizing xs with
  | nil => simpa using h
  | cons o offs ih =>
    rw [List.mapM_cons] at h
    cases ho : read o with
    | trap c => simp [ho] at h
    | stuck msg => simp [ho] at h
    | ok value =>
      cases ht : offs.mapM read with
      | trap c => simp [ho, ht] at h
      | stuck msg => simp [ho, ht] at h
      | ok rest =>
        rw [List.map_cons, ih ht, ho]
        simpa [ho, ht, sample] using h

private def SuffixOutcome (offs : List Int) (rd : Int → Clif.Res (BitVec 16))
    (value : Clif.Val) (mem : Clif.Mem) : Clif.Outcome → Prop
  | .returned vs m => (∃ reads, offs.mapM rd = .ok reads) ∧ vs = [value] ∧ m = mem.leave
  | .trapped c => offs.mapM rd = .trap c
  | .stuck msg => offs.mapM rd = .stuck msg
  | .outOfFuel => True

private theorem SuffixOutcome.cons {offs rd value mem outcome off x}
    (hx : rd off = .ok x) (h : SuffixOutcome offs rd value mem outcome) :
    SuffixOutcome (off :: offs) rd value mem outcome := by
  cases outcome with
  | returned vs m =>
    obtain ⟨⟨xs, hr⟩, hv, hm⟩ := h
    exact ⟨⟨x :: xs, by simp [List.mapM_cons, hx, hr]⟩, hv, hm⟩
  | trapped c =>
    change offs.mapM rd = .trap c at h
    simp [SuffixOutcome, List.mapM_cons, hx, h]
  | stuck msg =>
    change offs.mapM rd = .stuck msg at h
    simp [SuffixOutcome, List.mapM_cons, hx, h]
  | outOfFuel => trivial

private theorem Script.run {ptr ret offs i known body result}
    (code : Script ptr ret offs i known body result) {env : Clif.Env} {p : Clif.Program}
    (all : List Int) (addr : BitVec 64) (s : Clif.State) (fuel : Nat)
    (hdrop : all.drop i = offs) (hb : s.frame.body = body) (hp : s.frame.regs ptr = some ⟨.i64, addr⟩)
    (ht : s.frame.term = .ret [ret]) (hr : Clif.AbiParam.tys s.frame.func.sig.returns = [.i32])
    (hc : s.callers = []) (hs : s.frame.slots = [])
    (holds : Holds (all.map (fun off => sample (readAt s.mem addr off))) known s.frame.regs) :
    SuffixOutcome offs (readAt s.mem addr)
      ⟨.i32, result.eval (all.map fun off => sample (readAt s.mem addr off))⟩ s.mem
      (Clif.runLoop env p fuel s) := by
  induction code generalizing s fuel with
  | done get =>
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Clif.runLoop_succ, step_ret hb ht (holds _ _ get) hr hc hs]
      exact ⟨⟨[], rfl⟩, rfl, rfl⟩
  | @load offs i known body result off dst fresh tail ih =>
    cases fuel with
    | zero => trivial
    | succ fuel =>
      rw [Clif.runLoop_succ, step_load hb hp]
      cases hread : readAt s.mem addr off with
      | trap c => simp [SuffixOutcome, List.mapM_cons, hread]
      | stuck m => simp [SuffixOutcome, List.mapM_cons, hread]
      | ok x =>
        let u := write s body dst ⟨.i16, x⟩
        have hi : all[i]? = some off := by
          simpa [List.head?_drop] using congrArg List.head? hdrop
        have hi' : ((all.map fun off => sample (readAt s.mem addr off))[i]?.getD 0) = x := by
          simp [List.getElem?_map, hi, hread, sample]
        have hd : all.drop (i + 1) = offs := by
          rw [← List.drop_drop, hdrop]
          rfl
        have hu : Holds (all.map fun off => sample (readAt u.mem addr off)) ((dst, .raw i) :: known) u.frame.regs := by
          simpa only [u, write, Binding.eval, hi'] using holds.push dst (.raw i)
        have pu : u.frame.regs ptr = some ⟨.i64, addr⟩ :=
          (Clif.Regs.set_other _ _ (Ne.symm fresh)).trans hp
        exact SuffixOutcome.cons hread (ih u fuel hd rfl pu ht hr hc hs hu)
  | @sext offs i known body result src atIndex dst fresh get tail ih =>
    cases fuel with
    | zero => trivial
    | succ fuel =>
      let samples := all.map fun off => sample (readAt s.mem addr off)
      let v := Binding.eval samples (.sum (.read atIndex))
      let u := write s body dst v
      have hv : s.frame.regs src = some ⟨.i16, samples[atIndex]?.getD 0⟩ := holds _ _ get
      have hstep : Clif.step env p s = .next u := step_extend (by decide) hb hv
      rw [Clif.runLoop_succ, hstep]
      have pu : u.frame.regs ptr = some ⟨.i64, addr⟩ :=
        (Clif.Regs.set_other _ _ (Ne.symm fresh)).trans hp
      exact ih u fuel hdrop rfl pu ht hr hc hs (holds.push dst (.sum (.read atIndex)))
  | @add offs i known body result lhs rhs a b dst fresh hl hr' tail ih =>
    cases fuel with
    | zero => trivial
    | succ fuel =>
      let samples := all.map fun off => sample (readAt s.mem addr off)
      let v := Binding.eval samples (.sum (.add a b))
      let u := write s body dst v
      have hl' : s.frame.regs lhs = some ⟨.i32, a.eval samples⟩ := holds _ _ hl
      have hr' : s.frame.regs rhs = some ⟨.i32, b.eval samples⟩ := holds _ _ hr'
      have hstep : Clif.step env p s = .next u := step_add hb hl' hr'
      rw [Clif.runLoop_succ, hstep]
      have pu : u.frame.regs ptr = some ⟨.i64, addr⟩ :=
        (Clif.Regs.set_other _ _ (Ne.symm fresh)).trans hp
      exact ih u fuel hdrop rfl pu ht hr hc hs (holds.push dst (.sum (.add a b)))

/-- The recognized source runs the original accesses with the original flags. Pure
instructions do not change memory or the order of observations, even on a fault. -/
theorem Source.run {f : Clif.Function} (q : Source f) {base : BitVec 64} {index : BitVec 32}
    {s : Clif.State} (entry : ClifEntry f [⟨.i64, base⟩, ⟨.i32, index⟩] s)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    OutcomeAt q.plan base index s.mem (Clif.runLoop env p fuel s) := by
  obtain ⟨b, hb, body, ht, _, hregs⟩ := entry.entry
  have eq : b = q.block := by simpa [Clif.Function.entry?, q.blocks] using hb.symm
  subst b
  rw [q.params] at hregs
  have hd := (List.nodup_cons.mp q.distinct).1
  have hbi : q.base ≠ q.index := by intro h; exact hd (by simp [h])
  have hbe : q.base ≠ q.ext := by intro h; exact hd (by simp [h])
  have hbase : s.frame.regs q.base = some ⟨.i64, base⟩ := by
    rw [← Option.some.inj hregs]
    simp [hbi]
  have hindex : s.frame.regs q.index = some ⟨.i32, index⟩ := by
    rw [← Option.some.inj hregs]
    simp
  cases fuel with
  | zero => trivial
  | succ fuel =>
    let x := extendBits q.plan.signedIndex 64 index
    let u := write s (baseAdd q.swapped q.ptr q.base q.ext :: q.rest) q.ext ⟨.i64, x⟩
    have hstep : Clif.step env p s = .next u := step_extend (by decide) (body.trans q.body) hindex
    rw [Clif.runLoop_succ, hstep]
    change OutcomeAt q.plan base index s.mem (Clif.runLoop env p fuel u)
    cases fuel with
    | zero => trivial
    | succ fuel =>
      let v := write u q.rest q.ptr ⟨.i64, base + x⟩
      have hbu : u.frame.regs q.base = some ⟨.i64, base⟩ := (Clif.Regs.set_other _ _ hbe).trans hbase
      have hxu : u.frame.regs q.ext = some ⟨.i64, x⟩ := Clif.Regs.set_same ..
      have hadd : Clif.step env p u = .next v := by
        cases h : q.swapped
        · exact step_add (show u.frame.body = addStmt .i64 q.ptr q.base q.ext :: q.rest by simp [u, write, baseAdd, h]) hbu hxu
        · have hbody : u.frame.body = addStmt .i64 q.ptr q.ext q.base :: q.rest := by simp [u, write, baseAdd, h]
          have ha := step_add (env := env) (p := p) hbody hxu hbu
          exact ha.trans (congrArg (fun bits : BitVec 64 =>
            Clif.StepResult.next (write u q.rest q.ptr ⟨.i64, bits⟩)) (BitVec.add_comm x base))
      rw [Clif.runLoop_succ, hadd]
      have hr : Clif.AbiParam.tys v.frame.func.sig.returns = [.i32] := by
        change Clif.AbiParam.tys s.frame.func.sig.returns = _
        rw [entry.func, q.sigRet]; rfl
      have hs : s.frame.slots = [] := by simpa [q.slots] using entry.slotIds
      have hi : Holds (q.plan.offsets.map fun off => sample (readAt v.mem (base + x) off)) [] v.frame.regs := by
        intro id expr h; simp at h
      have h := q.script.run (env := env) (p := p) q.plan.offsets (base + x) v fuel rfl rfl
        (Clif.Regs.set_same ..) (ht.trans q.term) hr entry.callers hs hi
      have hread : readAll q.plan base index s.mem = q.plan.offsets.mapM (readAt v.mem (base + x)) := rfl
      change OutcomeAt q.plan base index s.mem (Clif.runLoop env p fuel v)
      cases he : Clif.runLoop env p fuel v with
      | returned vals mem =>
        rw [he] at h
        obtain ⟨⟨xs, hxs⟩, hv, hm⟩ := h
        exact ⟨xs, hread.trans hxs, by rwa [samples_of_ok _ hxs] at hv, hm⟩
      | trapped c => rw [he] at h; exact hread.trans h
      | stuck msg => rw [he] at h; exact hread.trans h
      | outOfFuel => trivial

end E2E.HalfwordPlan
