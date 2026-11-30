import FV.E2E.I128CountSource

namespace E2E.I128WideUnary

open Backend

inductive Kind where
  | signCount | population
  deriving DecidableEq

def Kind.op : Kind → Clif.UnaryOp
  | .signCount => .cls | .population => .popcnt

def result (k : Kind) (s : Arm.ArmState) : Clif.Val :=
  ⟨.i128, Clif.Sem.unary k.op (I128Count.argument s).bits⟩

structure Source (f : Clif.Function) where
  kind : Kind
  block : Clif.Block
  src : Nat
  dest : Nat
  blocks : f.blocks = [block]
  params : block.params = [(src, .i128)]
  body : block.body = [⟨[dest], .unary kind.op .i128 src⟩]
  ret : block.term = .ret [dest]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }]

def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(src, .i128)] := b.params | none
  let [⟨[dest], .unary op .i128 _⟩] := b.body | none
  let kind ← match op with | .cls => some .signCount | .popcnt => some .population | _ => none
  if h : f.blocks = [b] ∧ b.params = [(src, .i128)] ∧
      b.body = [⟨[dest], .unary kind.op .i128 src⟩] ∧ b.term = .ret [dest] ∧ f.slots = [] ∧
      f.sig.params = [{ ty := .i128 }] ∧ f.sig.returns = [{ ty := .i128 }] then
    let ⟨hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨kind, b, src, dest, hb, hp, hi, ht, hs, ha, hr⟩
  else none

theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f [I128Count.argument s] cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [result a.kind s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = Clif.Regs.empty.set a.src (I128Count.argument s) := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128] := by rw [entered.func, a.signature.2]; rfl
  let t : Clif.State := { cs with frame := { cs.frame with regs := cs.frame.regs.set a.dest (result a.kind s), body := [] } }
  have first : Clif.step env p cs = .next t := by
    simp [Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, regs,
      Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure, I128Count.argument,
      Clif.continueWith, t, result] <;> rfl
  have second : Clif.step env p t = .done [result a.kind s] cs.mem.leave := by
    simp [t, Clif.step, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      result, hs, entered.callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, Clif.runLoop_succ, first]
  exact (Clif.runLoop_succ env p fuel t).trans (by rw [second])

end E2E.I128WideUnary
