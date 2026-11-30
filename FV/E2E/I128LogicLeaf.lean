import FV.E2E.I128LogicSource
import FV.E2E.I128LogicMachine

/-!
# End-to-end admission for i128 bitwise leaves

Compare the two symbolic result pairs from the original CLIF and the actual emitted
code. Neither lowering strategy nor the allocator is trusted; the check makes no
change to the emitted code. Equality of both directional truth tables covers every input.
-/

namespace E2E.I128Logic

open Backend Backend.Proof

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  results : source.result = machine.result

/-- Admit an actual artifact for a straight-line, register-only i128 bitwise leaf. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.result = machine.result then some ⟨source, machine, h⟩ else none

/-- The actual emitted artifact returns the exact original CLIF result in the native ABI
pair. Neither a lowering receipt nor a register-allocation proof is an extra premise. -/
theorem backend_correct_i128_logic_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f (arguments a.source.count s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) a.machine.code.length s
    Clif.runLoop env p (fuel + a.source.block.body.length + 1) cs =
      .returned [⟨.i128, xreg 1 final ++ xreg 0 final⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨bits, hb, source⟩ := a.source.run entered env p fuel
  obtain ⟨ret, pair, mem, program⟩ := a.machine.run (X := X) (H := H) entry
  have hbits : bits = xreg 1 (runX (ArmStepX X H fa) a.machine.code.length s) ++
      xreg 0 (runX (ArmStepX X H fa) a.machine.code.length s) :=
    hb.unique (a.results.symm ▸ pair)
  refine ⟨hbits ▸ source, ret, mem, program, ?_⟩
  intro addr b hv hbytes
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hbytes
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr b hv hbytes

end E2E.I128Logic
