import FV.Backend.Proof.RegallocInstsIntRegShift32
import FV.Backend.Proof.RegallocInstsIntRegShift64

namespace Backend.Proof

open Backend

theorem corr_aluRRRShift (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d n m : Nat) (sh : ShiftOpAndAmt) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRShift op sz (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr) sh) := by
  cases sz with
  | size32 => exact corr_aluRRRShift_size32 F ctx env op d n m sh
  | size64 => exact corr_aluRRRShift_size64 F ctx env op d n m sh

end Backend.Proof
