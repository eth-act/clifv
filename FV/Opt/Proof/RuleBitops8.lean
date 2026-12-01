import FV.Opt.Proof.RuleInfraAbs
import FV.Opt.Proof.RuleFloatArms

/-!
# `opts/bitops.isle` (part 8): conditions stripped by `truthy`

Each rule by the template that closes it (`RuleInfraAbs.lean`).
-/

set_option linter.unusedSimpArgs false

namespace Opt.Proof

open Isle Isle.Opt
attribute [local implicit_reducible] Clif.Ty.width Clif.VShape.width

set_option maxHeartbeats 4000000 in
/-- `bitops.isle:126`. -/
theorem ok_rule_bitops_126 {p : Isle.Program} (hd : Data p) : RuleOk p rule_bitops_126 := by
  rule_auto_t rule_bitops_126

set_option maxHeartbeats 4000000 in
/-- `bitops.isle:127`. -/
theorem ok_rule_bitops_127 {p : Isle.Program} (hd : Data p) : RuleOk p rule_bitops_127 := by
  rule_auto_t rule_bitops_127

set_option maxHeartbeats 4000000 in
/-- `bitops.isle:129`. -/
theorem ok_rule_bitops_129 {p : Isle.Program} (hd : Data p) : RuleOk p rule_bitops_129 := by
  rule_intro rule_bitops_129
  rule_lhs hG
  all_goals rule_truthy_iflet
  all_goals truthy_value_type
  all_goals opt_split_i128
  all_goals opt_split_int
  rule_scalar_zero_rhs
  all_goals (opt_some_subst; (try opt_val_ty_subst); rule_finish_t)

end Opt.Proof
