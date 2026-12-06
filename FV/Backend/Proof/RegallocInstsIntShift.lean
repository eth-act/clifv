import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_aluRRRExtend (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d n m : Nat) (e : ExtendOp) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRExtend op sz (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr) e) := by
  cases op <;> cases sz <;> corr_tac

end Backend.Proof
