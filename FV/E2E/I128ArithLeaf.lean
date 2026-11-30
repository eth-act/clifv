import FV.E2E.I128ArithMachine
import FV.E2E.I128ArithSource

namespace E2E.I128Arith

open Backend Backend.Proof

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  spec : source.result = machine.out

/-- Check equality of the symbolic result from the original CLIF and the emitted code.
Neither legalization nor allocation is replayed or trusted by the checker. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : source.result = machine.out then some ⟨source, machine, h⟩ else none

/-- The actual native arithmetic leaf returns the original CLIF result in the ABI pair
and preserves memory, the program, the stack pointer, and callee-saved registers. -/
theorem backend_correct_i128_arith_leaf {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.machine.bin base ra s) (entered : ClifEntry f (a.source.profile.arguments s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) a.machine.code.length s
    Clif.runLoop env p (fuel + a.source.block.body.length + 1) cs =
      .returned [⟨.i128, xreg 1 final ++ xreg 0 final⟩] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  have src := a.source.run entered env p fuel
  obtain ⟨ret, hi, lo, mem, program⟩ := a.machine.run (X := X) (H := H) entry
  have hbits : xreg 1 (runX (ArmStepX X H fa) a.machine.code.length s) ++
      xreg 0 (runX (ArmStepX X H fa) a.machine.code.length s) = a.source.result.eval s := by
    rw [hi, lo, a.spec]
    rfl
  have eq := congrArg (fun b : BitVec 128 => (⟨.i128, b⟩ : Clif.Val)) hbits
  rw [eq]
  refine ⟨src, ret, mem, program, ?_⟩
  intro addr b hv hbytes
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hbytes
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr b hv hbytes

end E2E.I128Arith
