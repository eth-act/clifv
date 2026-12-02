import FV.Opt.Proof.RuleShiftsExtend

/-!
# Part 2 of 2 of `RuleShifts3.lean`

`FV/Opt/Proof/RuleShifts3.lean` imports its parts (split to bound the elaboration memory of a
module; theorems distributed round-robin). See that module for the templates used.
-/

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Opt.Proof

open Isle Isle.Opt

-- In this module `kbv` first tries `kbv_amt` (`RuleInfraShiftAmt.lean`) on the isolated goal, under
-- `kbv_guard` (a failure, also a runtime exception, falls through to the general search).
open Lean Elab Tactic in
local elab_rules : tactic
  | `(tactic| kbv) => Opt.Proof.KernelBV.isolate (do evalTactic (← `(tactic| kbv_guard 200000 kbv_amt)))

set_option maxHeartbeats 8000000 in
/-- `shifts.isle:50`. -/
theorem ok_rule_shifts_50 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_50 := by
  rule_shift_extend_prefix rule_shifts_50
  all_goals (rule_rhs_x []; opt_some_subst)
  all_goals (apply GraphOk.make_val hG (by opt_P); opt_node)
  all_goals try (show _ < _; assumption)
  rule_shift_extend_bits
  all_goals apply ShiftAmt.sshr_shl_setWidth_top
  all_goals first
  | (congr 1 <;> assumption)
  | exact shift_top_amount (by assumption) (by assumption)

set_option maxHeartbeats 8000000 in
/-- `shifts.isle:71`. -/
theorem ok_rule_shifts_71 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_71 := by
  rule_shift_extend_prefix rule_shifts_71
  all_goals rule_rhs []
  all_goals opt_some_subst
  all_goals apply Valuation.le_trans hle1 hle3
  all_goals opt_rw_lhs
  rule_shift_extend_bits
  all_goals symm
  all_goals apply ShiftAmt.sshr_shl_signExtend
  all_goals first
  | (congr 1 <;> assumption)
  | exact shift_width_pos _
  | (apply Nat.le_trans (Nat.add_le_add_left (Nat.mod_le _ _) _); omega)

end Opt.Proof
