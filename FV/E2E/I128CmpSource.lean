import FV.E2E.Statement

namespace E2E.I128Cmp
open Backend Backend.Proof

/-- Calling convention arguments are the low/high GPR pairs x0/x1 and x2/x3. -/
def arguments (s : Arm.ArmState) : List Clif.Val :=
  [⟨.i128, xreg 1 s ++ xreg 0 s⟩, ⟨.i128, xreg 3 s ++ xreg 2 s⟩]

def result (cc : Clif.IntCC) (s : Arm.ArmState) : Clif.Val :=
  ⟨.i8, Clif.Sem.bool8 (Clif.Sem.intcc cc (xreg 1 s ++ xreg 0 s) (xreg 3 s ++ xreg 2 s))⟩

structure Source (f : Clif.Function) where
  cc : Clif.IntCC
  block : Clif.Block
  x : Clif.ValueId
  y : Clif.ValueId
  dst : Clif.ValueId
  ne : x ≠ y
  blocks : f.blocks = [block]
  params : block.params = [(x, .i128), (y, .i128)]
  body : block.body = [⟨[dst], .icmp cc .i128 x y⟩]
  ret : block.term = .ret [dst]
  slots : f.slots = []
  signature : f.sig.params = [{ ty := .i128 }, { ty := .i128 }] ∧ f.sig.returns = [{ ty := .i8 }]

/-- Recognize an i128 comparison on two ABI arguments returning its i8 Boolean result. -/
def checkSource (f : Clif.Function) : Option (Source f) := do
  let [b] := f.blocks | none
  let [(x, .i128), (y, .i128)] := b.params | none
  let [⟨[dst], .icmp cc .i128 _ _⟩] := b.body | none
  if h : x ≠ y ∧ f.blocks = [b] ∧ b.params = [(x, .i128), (y, .i128)] ∧
      b.body = [⟨[dst], .icmp cc .i128 x y⟩] ∧ b.term = .ret [dst] ∧ f.slots = [] ∧
      f.sig.params = [{ ty := .i128 }, { ty := .i128 }] ∧ f.sig.returns = [{ ty := .i8 }] then
    let ⟨hne, hb, hp, hi, ht, hs, ha, hr⟩ := h
    some ⟨cc, b, x, y, dst, hne, hb, hp, hi, ht, hs, ha, hr⟩
  else none

theorem Source.run {f : Clif.Function} (a : Source f)
    {s : Arm.ArmState} {cs : Clif.State} (entered : ClifEntry f (arguments s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    Clif.runLoop env p (fuel + 2) cs = .returned [result a.cc s] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entered.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  rw [a.params] at hregs
  have regs : cs.frame.regs = (Clif.Regs.empty.set a.x ⟨.i128, xreg 1 s ++ xreg 0 s⟩).set
      a.y ⟨.i128, xreg 3 s ++ xreg 2 s⟩ := (Option.some.inj hregs).symm
  have hs : cs.frame.slots = [] := by simpa [a.slots] using entered.slotIds
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i8] := by
    rw [entered.func, a.signature.2]; rfl
  let next : Clif.State := { cs with frame := { cs.frame with
    regs := cs.frame.regs.set a.dst (result a.cc s), body := [] } }
  have first : Clif.step env p cs = .next next := by
    simp [Clif.step, hbody, a.body, Clif.evalInst, Clif.Frame.get, Clif.Frame.getAs, regs,
      Clif.Res.ofOption, Clif.Val.as?, bind, Clif.Res.bind, pure, Clif.continueWith,
      a.ne, Ne.symm a.ne, next, result, Clif.Sem.icmp] <;> rfl
  have second : Clif.step env p next = .done [result a.cc s] cs.mem.leave := by
    simp [next, Clif.step, hterm, a.ret, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
      Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
      result, hs, entered.callers, Clif.Mem.free]
    exact congrArg Clif.Mem.leave (by cases cs.mem; simp)
  rw [show fuel + 2 = (fuel + 1) + 1 from rfl, Clif.runLoop_succ, first]
  exact (Clif.runLoop_succ env p fuel next).trans (by rw [second])

end E2E.I128Cmp
