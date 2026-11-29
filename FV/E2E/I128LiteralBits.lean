import FV.E2E.I128LiteralBitsSource
import FV.E2E.I128LiteralBitsMachine

namespace E2E.I128LiteralBits
open Backend Backend.Proof

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  result : source.result = machine.expected

/-- Check the exact observable result of the original closed CLIF block against the laid-out
native constant materialization, bit reversal, and equality comparison. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.result = machine.expected then some ⟨source, machine, h⟩ else none

theorem backend_correct_i128_literal_bits {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f [] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) (a.machine.body.length + 1) s
    Clif.runLoop env p (fuel + a.source.block.body.length + 1) cs =
      .returned [⟨.i8, (xreg 0 final).setWidth 8⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, bits⟩ := I128Cmp.leaf_run (X := X) (H := H) (labels := [])
    a.machine.layout (by simpa [Machine.body] using a.machine.lines) entry a.machine.bodyLines
    (fun env => a.machine.bodySteps env s) (good := fun t => (xreg 0 t).setWidth 8 = a.machine.expected)
    (fun _ h => by simpa only [xreg, Arm.r_of_w_different (by decide : Arm.StateField.GPR 0#5 ≠ .PC)] using h)
  rw [bits, ← a.result]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128LiteralBits
