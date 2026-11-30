import FV.E2E.I128SelectArm

namespace E2E.I128Select
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

structure Checked (csdb : Bool) (f : Clif.Function) (fa : FnAsm) where
  source : Source csdb f
  entry : Lbl
  bin : FnBin
  layout : fa.layout = .ok bin
  shape : fa.lines.toList = .label entry :: (code source.pred source.input source.output ++ [.ins .ret])
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Check the original selector and the exact emitted artifact. The settings argument is
part of the certificate: the no-barrier machine sequence cannot certify a guarded selector
when CSDB is enabled. -/
def check (csdb : Bool) (f : Clif.Function) (fa : FnAsm) : Option (Checked csdb f fa) := do
  let a ← checkSource csdb f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (code a.pred a.input a.output ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hc : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, hb, h, hc.1, hc.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_select {csdb : Bool} {f : Clif.Function} {fa : FnAsm} (a : Checked csdb f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f (arguments a.source.input a.source.output s) cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) ((code a.source.pred a.source.input a.source.output).length + 1) s
    Clif.runLoop env p (fuel + a.source.pred.fuel a.source.input) cs = .returned [a.source.output.read 0 final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, valueEq⟩ := leaf_run (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry (codeLines a.source.pred a.source.input a.source.output)
    (fun e => codeSteps e s a.source.pred a.source.input a.source.output a.source.supported)
    (good := fun t => a.source.output.read 0 t = result a.source.output (a.source.pred.eval a.source.input s) s)
    (fun _ h => by rw [Width.read_pc]; exact h)
  rw [valueEq]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128Select
