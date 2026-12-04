import FV.Backend.Proof.RegallocInstsZRShiftRn32
import FV.Backend.Proof.RegallocInstsZRShiftRn64

namespace Backend.Proof

open Backend

theorem corr_aluRRRShift_rnZ (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d m : Nat) (sh : ShiftOpAndAmt) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRShift op sz (r.getD 0 .xzr) .xzr (r.getD 1 .xzr) sh) := by
  cases sz with
  | size32 => exact corr_aluRRRShift_rnZ_size32 F ctx env op d m sh
  | size64 => exact corr_aluRRRShift_rnZ_size64 F ctx env op d m sh

end Backend.Proof
