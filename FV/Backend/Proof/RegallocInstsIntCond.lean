import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_cset (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (c : Cond) (d : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩] (fun r => .cset (r.getD 0 .xzr) c) := by
  cases c <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_csel (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (c : Cond) (d n m : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .csel (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr) c) := by
  cases c <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_ccmp (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (sz : OperandSize)
    (nzcv : NZCV) (c : Cond) (n m : Nat) :
    Corr F ctx env #[⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .ccmp sz (r.getD 0 .xzr) (r.getD 1 .xzr) nzcv c) := by
  cases c <;> cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_ccmpImm (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (sz : OperandSize)
    (imm : Nat) (nzcv : NZCV) (c : Cond) (n : Nat) :
    Corr F ctx env #[⟨n, .int, .use, .early, .reg⟩]
      (fun r => .ccmpImm sz (r.getD 0 .xzr) imm nzcv c) := by
  by_cases hi : imm < 32 <;> cases c <;> cases sz <;> corr_tac


end Backend.Proof
