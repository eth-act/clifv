import FV.E2E.Statement

namespace E2E.I128LiteralBits

private inductive Op where
  | lit (v : BitVec 64)
  | concat (lo hi : Nat)
  | reverse (x : Nat)
  | compare (c : Clif.IntCC) (x y : Nat)

private def Op.inst : Op → Clif.Inst
  | .lit v => .iconst .i64 v
  | .concat lo hi => .iconcat .i64 lo hi
  | .reverse x => .unary .bitrev .i128 x
  | .compare c x y => .icmp c .i128 x y

private def decode (st : Clif.Stmt) : Option { p : Nat × Op // st = ⟨[p.1], p.2.inst⟩ } :=
  match st with
  | ⟨[d], .iconst .i64 v⟩ => some ⟨(d, .lit v), rfl⟩
  | ⟨[d], .iconcat .i64 lo hi⟩ => some ⟨(d, .concat lo hi), rfl⟩
  | ⟨[d], .unary .bitrev .i128 x⟩ => some ⟨(d, .reverse x), rfl⟩
  | ⟨[d], .icmp c .i128 x y⟩ => some ⟨(d, .compare c x y), rfl⟩
  | _ => none

private abbrev Regs := Std.HashMap Nat Clif.Val

private def asWord (r : Regs) (x : Nat) (ty : Clif.Ty) : Option (BitVec ty.width) := do
  (← r[x]?).as? ty

private def Op.eval (r : Regs) : Op → Option Clif.Val
  | .lit v => some ⟨.i64, v⟩
  | .concat lo hi => do
    let a ← asWord r lo .i64
    let b ← asWord r hi .i64
    return ⟨.i128, b ++ a⟩
  | .reverse x => do return ⟨.i128, (← asWord r x .i128).reverse⟩
  | .compare c x y => do return ⟨.i8, Clif.Sem.icmp c (← asWord r x .i128) (← asWord r y .i128)⟩

private def evaluate (d : Nat) (r : Regs) : List Clif.Stmt → Option (BitVec 8)
  | [] => asWord r d .i8
  | st :: rest => do
    let op ← decode st
    let v ← op.val.2.eval r
    evaluate d (r.insert op.val.1 v) rest

structure Source (f : Clif.Function) where
  block : Clif.Block
  dest : Nat
  result : BitVec 8
  blocks : f.blocks = [block]
  slots : f.slots = []
  params : block.params = []
  sig : f.sig.params = [] ∧ f.sig.returns = [{ ty := .i8 }]
  term : block.term = .ret [dest]
  evaluates : evaluate dest {} block.body = some result

/-- Compute the real CLIF result for a closed, pure literal/reversal block. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let .ret [d] := b.term | none
  if h : f.blocks = [b] ∧ f.slots = [] ∧ b.params = [] ∧
      (f.sig.params = [] ∧ f.sig.returns = [{ ty := .i8 }]) ∧ b.term = .ret [d] then
    let ⟨hb, hs, hp, hsig, ht⟩ := h
    match he : evaluate d {} b.body with
    | some v => some ⟨b, d, v, hb, hs, hp, hsig, ht, he⟩
    | none => none
  else none

private def Agrees (r : Regs) (rr : Clif.Regs) : Prop := ∀ x v, r[x]? = some v → rr x = some v

private theorem Agrees.insert {r : Regs} {rr : Clif.Regs} (h : Agrees r rr) (x : Nat) (v : Clif.Val) :
    Agrees (r.insert x v) (rr.set x v) := by
  intro k z hk
  by_cases e : k = x
  · subst k; simpa using hk
  · rw [Clif.Regs.set_other _ _ e]
    exact h _ _ (by simpa [Std.HashMap.getElem?_insert, Ne.symm e] using hk)

private theorem as_reg {r : Regs} {rr : Clif.Regs} (h : Agrees r rr)
    {x : Nat} {ty : Clif.Ty} {bits : BitVec ty.width} (hp : asWord r x ty = some bits) :
    rr x = some ⟨ty, bits⟩ := by
  simp only [asWord, bind, Option.bind_eq_some_iff] at hp
  obtain ⟨⟨tag, v⟩, hv, hty⟩ := hp
  by_cases e : tag = ty
  · subst tag
    simp [Clif.Val.as?] at hty
    subst v
    exact h _ _ hv
  · simp [Clif.Val.as?, e] at hty

private theorem evalOp {r : Regs} {fr : Clif.Frame} {m : Clif.Mem} (h : Agrees r fr.regs)
    {o : Op} {v : Clif.Val} (he : o.eval r = some v) : Clif.evalInst fr m o.inst = .ok ([v], m) := by
  cases o with
  | lit x => cases Option.some.inj he; rfl
  | concat l j =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨lo, hl, hi, hh, rfl⟩ := he
    simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, as_reg h hl, as_reg h hh,
      Clif.Ty.double?, Clif.Sem.iconcat, Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure] <;> rfl
  | reverse x =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨a, ha, rfl⟩ := he
    simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, as_reg h ha, Clif.Sem.unary,
      Clif.Sem.bitrev, Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure] <;> rfl
  | compare c x y =>
    simp only [Op.eval, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨a, ha, b, hb, rfl⟩ := he
    simp [Op.inst, Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, as_reg h ha, as_reg h hb,
      Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure] <;> rfl

private theorem source_steps {f : Clif.Function} (a : Source f)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) (stmts : List Clif.Stmt) {cs : Clif.State}
    {r : Regs} (body : cs.frame.body = stmts) (term : cs.frame.term = a.block.term)
    (ty : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i8]) (callers : cs.callers = [])
    (slots : cs.frame.slots = []) (agree : Agrees r cs.frame.regs)
    (he : evaluate a.dest r stmts = some a.result) :
    Clif.runLoop env p (fuel + stmts.length + 1) cs = .returned [⟨.i8, a.result⟩] cs.mem.leave := by
  induction stmts generalizing cs r with
  | nil =>
    have hr := as_reg agree he
    rw [show fuel + [].length + 1 = fuel + 1 from rfl, Clif.runLoop_succ]
    simp [Clif.step, body, term, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get, hr,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, ty, Clif.checkTys, slots, callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  | cons st rest ih =>
    cases dh : decode st with
    | none => simp [evaluate, dh] at he
    | some op =>
      obtain ⟨⟨d, o⟩, eq⟩ := op
      cases hv : o.eval r with
      | none => simp [evaluate, dh, hv] at he
      | some v =>
        have hr : evaluate a.dest (r.insert d v) rest = some a.result := by simpa [evaluate, dh, hv] using he
        let u : Clif.State := { cs with frame := { cs.frame with regs := cs.frame.regs.set d v, body := rest } }
        have hstep : Clif.step env p cs = .next u := by
          rw [Clif.step_inst env p cs st rest body (by rw [eq]; cases o <;> simp [Op.inst])
            (by rw [eq]; cases o <;> simp [Op.inst]), eq, evalOp (m := cs.mem) agree hv]
          rfl
        rw [show fuel + (st :: rest).length + 1 = (fuel + rest.length + 1) + 1 from rfl,
          Clif.runLoop_succ, hstep]
        exact ih (cs := u) rfl term ty callers slots (agree.insert d v) hr

theorem Source.run {f : Clif.Function} (q : Source f) {cs : Clif.State} (h : ClifEntry f [] cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + q.block.body.length + 1) cs = .returned [⟨.i8, q.result⟩] cs.mem.leave := by
  obtain ⟨b, hb, body, term, _, _⟩ := h.entry
  have eq : b = q.block := by simpa [Clif.Function.entry?, q.blocks] using hb.symm
  subst b
  have agree : Agrees {} cs.frame.regs := fun _ _ h => by simp at h
  have ty : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i8] := by rw [h.func, q.sig.2]; rfl
  have slots : cs.frame.slots = [] := by simpa [q.slots] using h.slotIds
  exact source_steps q env p fuel q.block.body body term ty h.callers slots agree q.evaluates

end E2E.I128LiteralBits
