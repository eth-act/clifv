import FV.Backend.Proof.RegallocCover
import FV.E2E.GuardedVecMem

namespace Backend.Proof

set_option maxHeartbeats 4000000 in
/-- The checked assignment of a native 16-byte load emits executable
straight-line code, including any stack-offset materialization. -/
theorem linesOk_assignedQLoad {ctx : FnCtx} {am : AMode} {d : Nat} {fl : Clif.MemFlags}
    {regs : Array Reg} {i' : MInst} (hm : QMemAddr am)
    (hasg : (MInst.load .fpuLoad128 (.vreg d .float) am fl).assign regs = .ok i') :
    LinesOk ctx i' ∧ (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) := by
  cases hm <;> assign_inv hasg <;>
    exact ⟨linesOk_load _ _ _ _ _ (fun _ h => AMode.noConfusion h),
      fun _ h => MInst.noConfusion h, fun _ h => MInst.noConfusion h⟩

set_option maxHeartbeats 4000000 in
/-- The checked assignment of a native 16-byte store emits executable
straight-line code, including any stack-offset materialization. -/
theorem linesOk_assignedQStore {ctx : FnCtx} {am : AMode} {d : Nat} {fl : Clif.MemFlags}
    {regs : Array Reg} {i' : MInst} (hm : QMemAddr am)
    (hasg : (MInst.store .fpuStore128 (.vreg d .float) am fl).assign regs = .ok i') :
    LinesOk ctx i' ∧ (∀ ds, i' ≠ .args ds) ∧ (∀ us, i' ≠ .rets us) := by
  cases hm <;> assign_inv hasg <;>
    exact ⟨linesOk_store _ _ _ _ _ (fun _ h => AMode.noConfusion h),
      fun _ h => MInst.noConfusion h, fun _ h => MInst.noConfusion h⟩

end Backend.Proof
