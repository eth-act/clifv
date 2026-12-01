import FV.Opt.Proof.RuleIntRetry
import FV.Opt.Proof.RuleInfraShiftAmt
import FV.Opt.Proof.RuleShiftsConstSem

namespace Opt.Proof
open Isle Isle.Opt

theorem rotate_data_width_pos (ty : Clif.Ty) : 0 < ty.width := by
  cases ty <;> decide

set_option hygiene false in
macro "rule_rotate_inverse " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_no_iflets
  rule_lhs hG
  all_goals rule_rhs []
  all_goals apply Valuation.le_trans hle1 hle3
  all_goals opt_rw_lhs
  all_goals opt_cases_val
  all_goals simp only [Clif.Sem.shift, Clif.Sem.rotl, Clif.Sem.rotr, Clif.Sem.shiftAmt,
    Clif.Val.bits, Option.some.injEq] at *
  all_goals subst_vars
  all_goals apply val_congr
  all_goals symm
  all_goals first | apply KernelBV.rotateRight_rotateLeft_of_lt | apply KernelBV.rotateLeft_rotateRight_of_lt
  all_goals exact Nat.mod_lt _ (rotate_data_width_pos _)))

set_option hygiene false in
macro "rule_fixed_shift_mask " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_lhs hG
  all_goals (try opt_val_ty_subst)
  opt_cases_val
  all_goals opt_split_i128
  all_goals opt_split_int
  all_goals rule_iflets_c [tyBits_fixed, tyMask_ofClif, tyMask_ofClif_i128,
    Rust.tyUmax, panics_throw_bind, except_throw_bind, toExt_throw, tyInt_ofClif_notInt]
  all_goals (rule_rhs_x [tyBits_fixed, tyMask_ofClif, tyMask_ofClif_i128, Rust.tyUmax,
    panics_throw_bind, except_throw_bind, toExt_throw, tyInt_ofClif_notInt]; opt_some_subst)
  all_goals rule_finish_x))

theorem fixed_rotl_allOnes {w : Nat} (n : Nat) :
    (BitVec.allOnes w).rotateLeft n = BitVec.allOnes w := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [BitVec.getMsbD_rotateLeft, BitVec.getMsbD_allOnes, hi, decide_true, Bool.true_and]
  exact decide_eq_true (Nat.mod_lt _ (by omega))

theorem fixed_rotr_allOnes {w : Nat} (n : Nat) :
    (BitVec.allOnes w).rotateRight n = BitVec.allOnes w := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [BitVec.getMsbD_rotateRight, BitVec.getMsbD_allOnes, hi, decide_true, Bool.true_and]
  split
  · exact decide_eq_true (Nat.mod_lt _ (by omega))
  · exact decide_eq_true (by omega)

set_option hygiene false in
macro "rule_constant_shift " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_no_iflets
  rule_lhs hG
  all_goals opt_split_i128
  all_goals opt_split_int
  all_goals (rule_rhs_x [tyInt_ofClif_notInt]; opt_some_subst)
  all_goals (apply GraphOk.make_val hG (by opt_P); opt_node)
  all_goals opt_cases_val
  all_goals try simp only [Clif.Sem.shift, Clif.Val.bits, Option.some.injEq] at *
  all_goals try simp (disch := assumption) only [asU64_imm64OfBits, Int.natCast_eq_zero,
    toNat_eq_zero_iff] at *
  all_goals subst_vars
  all_goals first | rfl | apply val_congr
  all_goals first
  | (simp [Clif.Sem.rotr, fixed_rotr_allOnes, fixed_rotl_allOnes, ShiftAmt.allOnes_sshiftRight, Clif.Sem.rotl, Clif.Sem.sshr]; done)
  | simp [Clif.Sem.ushr, Clif.Sem.ishl, Clif.Sem.sshr, Clif.Sem.rotl, Clif.Sem.rotr,
      BitVec.rotateRight_def, BitVec.rotateLeft_def]))

end Opt.Proof
