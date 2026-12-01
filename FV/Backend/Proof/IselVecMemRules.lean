import FV.Backend.Proof.IselFloatMem
import FV.Backend.Proof.IselVecMemArm

namespace Backend.Proof
open Isle Isle.Interp Isle.Aarch64
set_option maxRecDepth 20000

private theorem ctor_temp_writable_reg_q_iff (ctx : Ctx) (st : LState) (v : V) (st' : LState) :
    externCtor ctx T.temp_writable_reg [.ty (.vec 64 2 true)] st = .ok (v, st') ↔
      v = .reg (st.fresh .float).1 ∧ st' = (st.fresh .float).2 := by
  change ExtResult.ok (.reg (st.fresh .float).1, (st.fresh .float).2) = .ok (v, st') ↔ _
  simp [eq_comm]

private theorem q_load_term : termOf program 539 = pure T.aarch64_fpuload128 := rfl
private theorem q_load_kind : T.aarch64_fpuload128.kind =
    .decl ⟨false, false, false, false⟩ (some .internal) none := rfl
private theorem q_load_rules : program.rulesOf 539 = [rule_inst_3644] := rfl
private theorem q_load_ctor : termOf program 1881 = pure T.«MInst.FpuLoad128» := rfl
private theorem q_load_ctor_kind : T.«MInst.FpuLoad128».kind = .enumVariant 63 := rfl

/-- The pinned 128-bit load helper allocates a SIMD temporary and emits the Q load. -/
theorem fpuload128_helper_ok (ctx : Ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {n : Nat} (hn : 40 ≤ n) {amv flv : V} {s s' : LState × Array RuleId} {v : V}
    (h : ApplyInternal program (sem ctx) cfg n 27 539 [amv, flv] s v s') :
    ∃ m, MInst.ofV (.data tyMInst VIdx.MInst.FpuLoad128 [.reg (s.1.fresh .float).1, amv, flv]) = some m ∧
      v = .reg (s.1.fresh .float).1 ∧ s'.1 = (s.1.fresh .float).2.emit m := by
  obtain ⟨st, tr⟩ := s
  have hp := data_program
  obtain ⟨_, _, _, hL, _, _, _, _, _, _, _, hm, he, rfl, rfl⟩ :=
    internal_split_first hc q_load_term q_load_kind rfl (by rw [q_load_rules]; simp; omega) h
  rw [q_load_rules] at hL
  isel_rule_cases hL
  mem_inv hp [ctor_temp_writable_reg_q_iff, q_load_ctor, q_load_ctor_kind] at hm he
  first | exact ⟨_, ‹_›, rfl, rfl⟩ | exact ⟨_, ‹_›, rfl⟩ | exact ⟨_, ‹_›⟩

private theorem q_store_term : termOf program 548 = pure T.aarch64_fpustore128 := rfl
private theorem q_store_kind : T.aarch64_fpustore128.kind =
    .decl ⟨false, false, false, false⟩ (some .internal) none := rfl
private theorem q_store_rules : program.rulesOf 548 = [rule_inst_3692] := rfl
private theorem q_store_ctor : termOf program 1882 = pure T.«MInst.FpuStore128» := rfl
private theorem q_store_ctor_kind : T.«MInst.FpuStore128».kind = .enumVariant 64 := rfl

/-- The pinned 128-bit store helper returns the Q store as a side effect. -/
theorem fpustore128_helper_ok (ctx : Ctx) {cfg : Config} (hc : cfg.checkOverlap = false)
    {n : Nat} (hn : 40 ≤ n) {amv flv r : V} {s s' : LState × Array RuleId} {v : V}
    (h : ApplyInternal program (sem ctx) cfg n 46 548 [amv, flv, r] s v s') :
    v = .data 46 0 [.data tyMInst VIdx.MInst.FpuStore128 [r, amv, flv]] ∧ s'.1 = s.1 := by
  obtain ⟨st, tr⟩ := s
  have hp := data_program
  obtain ⟨_, _, _, hL, _, _, _, _, _, _, _, hm, he, rfl, rfl⟩ :=
    internal_split_first hc q_store_term q_store_kind rfl (by rw [q_store_rules]; simp; omega) h
  rw [q_store_rules] at hL
  isel_rule_cases hL
  mem_inv hp [q_store_ctor, q_store_ctor_kind] at hm he

end Backend.Proof
