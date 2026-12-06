import FV.Backend.Proof.RegallocTac

/-!
# `OperandsSound` for the integer instructions (M6 proof)

Every integer straight-line `MInst` form the backend emits, with vreg operands, satisfies
`OperandsSound F (execMInst ctx env) (csem F ctx X)`: `os_of_corr` plus `Corr` by `corr_tac`.
-/

namespace Backend.Proof

open Backend

/-! ## ALU, three registers -/

set_option maxHeartbeats 4000000 in
theorem corr_aluRRR (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d n m : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .aluRRR op sz (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr)) := by
  cases op <;> cases sz <;> corr_tac

/-! ## Other integer forms -/

set_option maxHeartbeats 4000000 in
theorem corr_aluRRRR (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp3)
    (sz : OperandSize) (d n m a : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩, ⟨a, .int, .use, .early, .reg⟩]
      (fun r => .aluRRRR op sz (r.getD 0 .xzr) (r.getD 1 .xzr) (r.getD 2 .xzr) (r.getD 3 .xzr)) := by
  cases op <;> cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_aluRRImm12 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : ALUOp)
    (sz : OperandSize) (d n : Nat) (imm : Imm12) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .aluRRImm12 op sz (r.getD 0 .xzr) (r.getD 1 .xzr) imm) := by
  by_cases hi : imm.bits < 4096 <;> cases op <;> cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_bitRR (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : BitOp)
    (sz : OperandSize) (d n : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .bitRR op sz (r.getD 0 .xzr) (r.getD 1 .xzr)) := by
  cases op <;> cases sz <;> corr_tac

end Backend.Proof
