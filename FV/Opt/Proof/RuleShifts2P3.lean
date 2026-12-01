import FV.Opt.Proof.RuleExtEmbed
import FV.Opt.Proof.RuleInfraShiftAmt
import FV.Opt.Proof.RuleRestEmbedSshr
import FV.Opt.Proof.RuleRestEmbedRotl
import FV.Opt.Proof.RuleRestEmbedRotr
import FV.Opt.Proof.RuleIntRetry
import FV.Opt.Proof.RuleShiftsConstSem

/-!
# Part 3 of 3 of `RuleShifts2.lean`

`FV/Opt/Proof/RuleShifts2.lean` imports its parts (split to bound the elaboration memory of a
module; theorems distributed round-robin). See that module for the templates used.
-/

set_option linter.unusedSimpArgs false

namespace Opt.Proof

open Isle Isle.Opt

-- In this module `kbv` first tries `kbv_amt` (`RuleInfraShiftAmt.lean`) on the isolated goal, under
-- `kbv_guard` (a failure, also a runtime exception, falls through to the general search).
open Lean Elab Tactic in
local elab_rules : tactic
  | `(tactic| kbv) => Opt.Proof.KernelBV.isolate (do evalTactic (← `(tactic| kbv_guard 200000 kbv_amt)))

set_option maxHeartbeats 4000000

/-- `shifts.isle:142`. -/
theorem ok_rule_shifts_142 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_142 := by
  rule_auto_cat rule_shifts_142

private theorem rotate_data_width_pos (ty : Clif.Ty) : 0 < ty.width := by
  cases ty <;> decide

/-- `shifts.isle:205`. -/
theorem ok_rule_shifts_205 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_205 := by
  rule_intro rule_shifts_205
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
  all_goals apply KernelBV.rotateRight_rotateLeft_of_lt
  all_goals exact Nat.mod_lt _ (rotate_data_width_pos _)

/-- `shifts.isle:303`. -/
theorem ok_rule_shifts_303 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_303 := by
  rule_intro rule_shifts_303
  rule_lhs hG
  all_goals (try opt_val_ty_subst)
  opt_cases_val
  all_goals opt_split_i128
  all_goals opt_split_int
  all_goals rule_iflets_c [tyBits_fixed, tyMask_ofClif, tyMask_ofClif_i128,
    Rust.tyUmax, panics_throw_bind, except_throw_bind, toExt_throw, tyInt_ofClif_notInt]
  all_goals (rule_rhs_x [tyBits_fixed, tyMask_ofClif, tyMask_ofClif_i128, Rust.tyUmax,
    panics_throw_bind, except_throw_bind, toExt_throw, tyInt_ofClif_notInt]; opt_some_subst)
  all_goals rule_finish_x

/-- `shifts.isle:313`. -/
theorem ok_rule_shifts_313 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_313 := by
  first | rule_auto rule_shifts_313 | rule_auto_b rule_shifts_313 | rule_auto_i rule_shifts_313 | rule_auto_z rule_shifts_313

/-- `shifts.isle:318`. -/
theorem ok_rule_shifts_318 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_318 := by
  first | rule_auto rule_shifts_318 | rule_auto_b rule_shifts_318 | rule_auto_i rule_shifts_318 | rule_auto_z rule_shifts_318

private theorem rotr_allOnes {w : Nat} (n : Nat) :
    (BitVec.allOnes w).rotateRight n = BitVec.allOnes w := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  simp only [BitVec.getMsbD_rotateRight, BitVec.getMsbD_allOnes, hi, decide_true, Bool.true_and]
  split
  · exact decide_eq_true (Nat.mod_lt _ (by omega))
  · exact decide_eq_true (by omega)

set_option hygiene false in
local macro "rule_constant_shift " r:ident : tactic => `(tactic| (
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
  | (simp [Clif.Sem.rotr, rotr_allOnes]; done)
  | simp [Clif.Sem.ushr, Clif.Sem.rotr, BitVec.rotateRight_def]))

/-- `shifts.isle:323`. -/
theorem ok_rule_shifts_323 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_323 := by
  rule_constant_shift rule_shifts_323

/-- `shifts.isle:326`. -/
theorem ok_rule_shifts_326 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_326 := by
  rule_constant_shift rule_shifts_326

/-- `shifts.isle:331`. -/
theorem ok_rule_shifts_331 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_331 := by
  rule_constant_shift rule_shifts_331

end Opt.Proof
