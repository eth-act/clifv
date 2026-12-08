import FV.Opt.Proof.RuleShiftsConst

namespace Opt.Proof

open Isle Isle.Opt Clif

set_option maxHeartbeats 12000000 in
/-- `shifts.isle:152`. -/
theorem ok_rule_shifts_152 {p : Isle.Program} (hd : Data p) : RuleOk p rule_shifts_152 := by
  shifts_const_prefix rule_shifts_152 (first | shifts_const_rhs_w | rule_scalar_zero_rhs)

end Opt.Proof
