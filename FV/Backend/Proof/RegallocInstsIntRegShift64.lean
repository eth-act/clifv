import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_aluRRRShift_size64 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (d n m : Nat) (sh : ShiftOpAndAmt) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRShift op .size64 (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr) sh) := by
  obtain ⟨sop, amt⟩ := sh
  by_cases h64 : 64 ≤ amt <;> by_cases h32 : 32 ≤ amt <;> cases sop <;> cases op <;> corr_tac

end Backend.Proof
