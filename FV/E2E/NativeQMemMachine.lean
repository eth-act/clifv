import FV.Backend.Proof.RegallocCover
import FV.E2E.GuardedVecMem
import FV.E2E.ExecReads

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

/-- The source read guard covers all reads of a checked unscaled Q load. -/
theorem qLoad_unscaled_reads {ctx : FnCtx} {Rd : BitVec 64 → Prop} {d n : Nat} {off : Int}
    {fl : Clif.MemFlags} {c : CheckCtx} {wh : String} {ops : Array Operand} {regs : Array Reg}
    {i' : MInst} {s w : Arm.ArmState} {a : BitVec 64} {ps ps' : PState} {ls : List Line}
    (hops : (MInst.load .fpuLoad128 (.vreg d .float) (.unscaled (.vreg n .int) off) fl).operands = .ok ops)
    (hst : c.checkStatic wh ops (regs.map .reg) [] = .ok ())
    (hasg : (MInst.load .fpuLoad128 (.vreg d .float) (.unscaled (.vreg n .int) off) fl).assign regs = .ok i')
    (hlo : -256 ≤ off) (hhi : off < 256)
    (ha : amodeAddr ctx.slotBase (.unscaled (.vreg n .int) off) 16 (useVals ops regs s) w = some a)
    (hr : ∀ k < 16, Rd (a + BitVec.ofNat 64 k))
    (hl : i'.lines ctx ps = .ok (ls, ps')) (env : Env) : LinesReads env ls s Rd := by
  have hops' : ops = #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩] :=
    Except.ok.inj hops.symm
  subst ops
  have hok := allocOk_of_checkStatic hst
  obtain ⟨rd, rn, rfl⟩ := regs2 hok.size
  have hf := hok.fits
  simp [RegFits] at hf
  obtain ⟨⟨D, rfl, _⟩, ⟨N, rfl, hN⟩⟩ := hf
  have he : i' = .load .fpuLoad128 (.v D) (.unscaled (.x N) off) fl :=
    (Except.ok.inj hasg).symm
  subst i'
  have haddr : (AMode.unscaled (.x N) off).addr ctx LoadOp.fpuLoad128.bytes s = a := by
    simpa [amodeAddr, hlo, show off ≤ 255 by omega, useVals, Operand.isUse, regVal, lo64,
      AMode.addr, regX, LoadOp.bytes] using ha
  refine (mload_reads_all ctx (mm_unscaled hlo hhi N hN.1) hl env s).mono ?_
  rintro _ ⟨k, hk, rfl⟩
  simpa only [haddr] using hr k hk

end Backend.Proof
