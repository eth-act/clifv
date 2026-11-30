import FV.E2E.I128ArithMachine
import FV.E2E.I128ArithSource

namespace E2E.I128Arith

open Backend Backend.Proof

private def Overflow.ofClif (op : Clif.OverflowOp) : Option { o : Overflow // op = o.clif } :=
  match op with
  | .uaddOverflow => some ⟨⟨.add, false⟩, rfl⟩
  | .usubOverflow => some ⟨⟨.sub, false⟩, rfl⟩
  | .saddOverflow => some ⟨⟨.add, true⟩, rfl⟩
  | .ssubOverflow => some ⟨⟨.sub, true⟩, rfl⟩
  | _ => none

structure OverflowSource (f : Clif.Function) where
  block : Clif.Block
  op : Overflow
  x : Nat
  y : Nat
  dest : Nat
  flag : Nat
  distinctArgs : x ≠ y
  distinctResults : dest ≠ flag
  blocks : f.blocks = [block]
  slots : f.slots = []
  signature : f.sig.params = [{ty := .i128}, {ty := .i128}] ∧ f.sig.returns = [{ty := .i128}, {ty := .i8}]
  params : block.params = [(x, .i128), (y, .i128)]
  body : block.body = [⟨[dest, flag], .overflow op.clif .i128 x y⟩]
  term : block.term = .ret [dest, flag]

def checkOverflowSource (f : Clif.Function) : Option (OverflowSource f) := do
  let [b] := f.blocks | none
  let [⟨[d, flag], .overflow op .i128 x y⟩] := b.body | none
  let o ← Overflow.ofClif op
  if h : x ≠ y ∧ d ≠ flag ∧ f.blocks = [b] ∧ f.slots = [] ∧
      (f.sig.params = [{ty := .i128}, {ty := .i128}] ∧ f.sig.returns = [{ty := .i128}, {ty := .i8}]) ∧
      b.params = [(x, .i128), (y, .i128)] ∧
      b.body = [⟨[d, flag], .overflow o.val.clif .i128 x y⟩] ∧ b.term = .ret [d, flag] then
    let ⟨ha, hd, hb, hs, hsig, hp, hbody, ht⟩ := h
    some ⟨b, o.val, x, y, d, flag, ha, hd, hb, hs, hsig, hp, hbody, ht⟩
  else none

theorem OverflowSource.abi {f : Clif.Function} (a : OverflowSource f) :
    Stock.sigArgLocs128 f.sig = .ok (Profile.twoPairs.argLocs, 0) ∧
      Stock.retLocs128 f.sig = .ok [[.x 0, .x 1], [.x 2]] := by
  unfold Stock.sigArgLocs128 Stock.retLocs128 sigRets sigParamBytes sigArgLocs sigArgs
  rw [a.signature.1, a.signature.2]
  exact ⟨rfl, rfl⟩

private def lhs (s : Arm.ArmState) : BitVec 128 := xreg 1 s ++ xreg 0 s
private def rhs (s : Arm.ArmState) : BitVec 128 := xreg 3 s ++ xreg 2 s

private theorem OverflowSource.run {f : Clif.Function} (a : OverflowSource f)
    {s : Arm.ArmState} {cs : Clif.State} (entry : ClifEntry f (Profile.twoPairs.arguments s) cs)
    (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let r := Clif.Sem.overflow a.op.clif (lhs s) (rhs s)
    Clif.runLoop env p (fuel + 2) cs = .returned [⟨.i128, r.1⟩, Clif.Val.ofBool r.2] cs.mem.leave := by
  obtain ⟨b, hb, hbody, hterm, _, hregs⟩ := entry.entry
  have eq : b = a.block := by simpa [Clif.Function.entry?, a.blocks] using hb.symm
  subst b
  let x := lhs s
  let y := rhs s
  let v : Clif.Val := ⟨.i128, (Clif.Sem.overflow a.op.clif x y).1⟩
  let w := Clif.Val.ofBool (Clif.Sem.overflow a.op.clif x y).2
  have hr : Clif.AbiParam.tys cs.frame.func.sig.returns = [.i128, .i8] := by
    rw [entry.func, a.signature.2]; rfl
  have hslot : cs.frame.slots = [] := by simpa [a.slots] using entry.slotIds
  have hinit : (Clif.Regs.empty.set a.x ⟨.i128, x⟩).set a.y ⟨.i128, y⟩ = cs.frame.regs := by
    rw [a.params] at hregs
    exact Option.some.inj hregs
  have hx : cs.frame.regs a.x = some ⟨.i128, x⟩ := by rw [← hinit]; simp [a.distinctArgs]
  have hy : cs.frame.regs a.y = some ⟨.i128, y⟩ := by rw [← hinit]; simp
  have heval : Clif.evalInst cs.frame cs.mem (.overflow a.op.clif .i128 a.x a.y) = .ok ([v, w], cs.mem) := by
    simp [Clif.evalInst, Clif.Frame.getAs, Clif.Frame.get, hx, hy, Clif.Res.ofOption, Clif.Val.as?,
      bind, Clif.Res.bind, pure, v, w]
  let next : Clif.State := { cs with frame := { cs.frame with
    regs := (cs.frame.regs.set a.dest v).set a.flag w, body := [] } }
  have hstep : Clif.step env p cs = .next next := by
    rw [Clif.step_inst env p cs ⟨[a.dest, a.flag], .overflow a.op.clif .i128 a.x a.y⟩ []
      (hbody.trans a.body) (by simp) (by simp), heval]
    rfl
  rw [show fuel + 2 = fuel + 1 + 1 by omega, Clif.runLoop_succ, hstep]
  change Clif.runLoop env p (fuel + 1) next = .returned [v, w] cs.mem.leave
  rw [Clif.runLoop_succ]
  have hf : w.ty = .i8 := rfl
  have hd : v.ty = .i128 := rfl
  simp [next, Clif.step, hterm, a.term, Clif.stepTerm, Clif.Frame.getMany, Clif.Frame.get,
    Clif.Res.ofOption, bind, Clif.Res.bind, pure, Clif.returnValues, hr, Clif.checkTys,
    hslot, entry.callers, Clif.Mem.free, a.distinctResults, hf, hd]
  exact congrArg Clif.Mem.leave (by cases cs.mem; simp)

structure OverflowChecked (f : Clif.Function) (fa : FnAsm) where
  source : OverflowSource f
  machine : Machine fa
  result : machine.out = Pair.addSub source.op.op ⟨.input 1, .input 0⟩ ⟨.input 3, .input 2⟩
  flag : machine.extra = .overflow source.op.condition source.op.op source.op.op (.input 1) (.input 3) (.input 0) (.input 2)

def checkOverflow (f : Clif.Function) (fa : FnAsm) : Option (OverflowChecked f fa) := do
  let source ← checkOverflowSource f
  let machine ← checkMachine fa
  if h : machine.out = Pair.addSub source.op.op ⟨.input 1, .input 0⟩ ⟨.input 3, .input 2⟩ ∧
      machine.extra = .overflow source.op.condition source.op.op source.op.op (.input 1) (.input 3) (.input 0) (.input 2) then
    some ⟨source, machine, h.1, h.2⟩
  else none

/-- The checked artifact returns the wrapped i128 pair and the `i8` overflow
indicator in `x2`. No incoming flags or other uninitialized registers are assumed. -/
theorem backend_correct_i128_overflow_leaf {f : Clif.Function} {fa : FnAsm} (a : OverflowChecked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f (Profile.twoPairs.arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) a.machine.code.length s
    Clif.runLoop env p (fuel + 2) cs =
      .returned [⟨.i128, xreg 1 final ++ xreg 0 final⟩, ⟨.i8, (xreg 2 final).setWidth 8⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  have src := a.source.run entered env p fuel
  obtain ⟨ret, hi, lo, flag, mem, prog⟩ := a.machine.run_with_extra (X := X) (H := H) entry
  have hbits : xreg 1 (runX (ArmStepX X H fa) a.machine.code.length s) ++
      xreg 0 (runX (ArmStepX X H fa) a.machine.code.length s) =
      (Clif.Sem.overflow a.source.op.clif (lhs s) (rhs s)).1 := by
    rw [hi, lo, ← Pair.eval, a.result, Pair.addSub_eval, Overflow.result]
    rfl
  have eq := congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val)) hbits
  have hflag : (xreg 2 (runX (ArmStepX X H fa) a.machine.code.length s)).setWidth 8 =
      (Clif.Val.ofBool (Clif.Sem.overflow a.source.op.clif (lhs s) (rhs s)).2).bits := by
    rw [flag, a.flag]
    change (if a.source.op.condition.test (a.source.op.op.awc (xreg 1 s) (xreg 3 s)
        (a.source.op.op.low (xreg 0 s) (xreg 2 s)).2.c).2 then (1 : BitVec 64) else 0).setWidth 8 = _
    rw [a.source.op.flag]
    change (if (Clif.Sem.overflow a.source.op.clif (lhs s) (rhs s)).2 then (1 : BitVec 64) else 0).setWidth 8 = _
    generalize (Clif.Sem.overflow a.source.op.clif (lhs s) (rhs s)).2 = b
    cases b <;> rfl
  have eqflag := congrArg (fun b : BitVec 8 => (⟨.i8, b⟩ : Clif.Val)) hflag
  rw [eq, eqflag]
  refine ⟨src, ret, mem, prog, ?_⟩
  intro addr b hv hbytes
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hbytes
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr b hv hbytes

end E2E.I128Arith
