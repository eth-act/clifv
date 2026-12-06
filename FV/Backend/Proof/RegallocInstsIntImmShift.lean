import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_aluRRImmShift (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d n amt : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .aluRRImmShift op sz (r.getD 0 .xzr) (r.getD 1 .xzr) amt) := by
  by_cases h64 : 64 ≤ amt <;> by_cases h32 : 32 ≤ amt <;> cases op <;> cases sz <;> corr_tac

end Backend.Proof
