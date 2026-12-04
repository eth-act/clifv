import FV.Backend.Proof.RegallocTac
import FV.Backend.Proof.RegallocInstsZRShift32
import FV.Backend.Proof.RegallocInstsZRShift64

namespace Backend.Proof

open Backend

theorem corr_aluRRRShift_rdZ (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (n m : Nat) (sh : ShiftOpAndAmt) :
    Corr F ctx env #[⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRShift op sz .xzr (r.getD 0 .xzr) (r.getD 1 .xzr) sh) := by
  cases sz with
  | size32 => exact corr_aluRRRShift_rdZ_size32 F ctx env op n m sh
  | size64 => exact corr_aluRRRShift_rdZ_size64 F ctx env op n m sh

set_option maxHeartbeats 4000000 in
theorem corr_aluRRRExtend_rdZ (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (n m : Nat) (e : ExtendOp) :
    Corr F ctx env #[⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRExtend op sz .xzr (r.getD 0 .xzr) (r.getD 1 .xzr) e) := by
  cases op <;> cases sz <;> corr_tac

end Backend.Proof
