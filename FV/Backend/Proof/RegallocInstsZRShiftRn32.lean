import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_aluRRRShift_rnZ_size32 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (d m : Nat) (sh : ShiftOpAndAmt) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRShift op .size32 (r.getD 0 .xzr) .xzr (r.getD 1 .xzr) sh) := by
  obtain ⟨sop, amt⟩ := sh
  by_cases h64 : 64 ≤ amt <;> by_cases h32 : 32 ≤ amt <;> cases sop <;> cases op <;> corr_tac

end Backend.Proof
