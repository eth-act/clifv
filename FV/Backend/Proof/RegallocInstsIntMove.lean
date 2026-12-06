import FV.Backend.Proof.RegallocTac

namespace Backend.Proof

open Backend

set_option maxHeartbeats 4000000 in
theorem corr_mov (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (sz : OperandSize) (d n : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .mov sz (r.getD 0 .xzr) (r.getD 1 .xzr)) := by
  cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_movWide (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (op : MoveWideOp)
    (imm : MoveWideConst) (sz : OperandSize) (d : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩]
      (fun r => .movWide op (r.getD 0 .xzr) imm sz) := by
  by_cases hi : imm.bits < 65536 <;> by_cases h4 : 4 ≤ imm.shift <;> by_cases h2 : 2 ≤ imm.shift <;>
    cases op <;> cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_bitfieldMove (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (sz : OperandSize)
    (op : BfmOp) (d n immr imms : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .bitfieldMove sz op (r.getD 0 .xzr) (r.getD 1 .xzr) immr imms) := by
  by_cases h1 : 64 ≤ immr <;> by_cases h2 : 64 ≤ imms <;> by_cases h3 : 32 ≤ immr <;>
    by_cases h4 : 32 ≤ imms <;> cases op <;> cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_movK (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (imm : MoveWideConst)
    (sz : OperandSize) (n d : Nat) :
    Corr F ctx env #[⟨n, .int, .use, .early, .reg⟩, ⟨d, .int, .def, .late, .reuse 0⟩]
      (fun r => .movK (r.getD 1 .xzr) (r.getD 0 .xzr) imm sz) := by
  by_cases hi : imm.bits < 65536 <;> by_cases h4 : 4 ≤ imm.shift <;> by_cases h2 : 2 ≤ imm.shift <;>
    cases sz <;> corr_tac

set_option maxHeartbeats 4000000 in
theorem corr_extend (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (signed : Bool)
    (fromBits toBits d n : Nat) :
    Corr F ctx env #[⟨d, .int, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .extend (r.getD 0 .xzr) (r.getD 1 .xzr) signed fromBits toBits) := by
  cases signed
  · by_cases h1 : fromBits = 1
    · subst h1; corr_tac
    by_cases h2 : fromBits = 32 ∧ toBits = 64
    · obtain ⟨rfl, rfl⟩ := h2; corr_tac
    by_cases h4 : 32 ≤ fromBits - 1 <;> corr_tac
  · by_cases h3 : 32 < toBits <;> by_cases h4 : 32 ≤ fromBits - 1 <;>
      by_cases h5 : 64 ≤ fromBits - 1 <;> corr_tac


end Backend.Proof
