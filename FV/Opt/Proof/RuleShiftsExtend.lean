import FV.Opt.Proof.RuleRestEmbed
import FV.Opt.Proof.RuleShiftsConstSem
import FV.Opt.Proof.RuleInfraShiftAmt

namespace Opt.Proof
open Isle Isle.Opt

theorem shift_width_diff (wide narrow : Clif.Ty) (h : narrow.width ≤ wide.width) :
    Rust.asU64 ((CTy.ofClif wide).bits - (CTy.ofClif narrow).bits : Int) =
      ((wide.width - narrow.width : Nat) : Int) := by
  cases wide <;> cases narrow <;> first | rfl | exact absurd h (by decide)

theorem shift_width_pos (t : Clif.Ty) : 0 < t.width := by
  cases t <;> decide

theorem shift_top_amount {narrow wide : Clif.Ty} {k : Nat}
    (hn : narrow.width < wide.width) (hk : k = wide.width - narrow.width) :
    narrow.width + k % wide.width = wide.width := by
  have hp := shift_width_pos narrow
  rw [Nat.mod_eq_of_lt (show k < wide.width by omega)]
  omega

set_option hygiene false in
macro "rule_shift_extend_prefix " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_lhs hG
  all_goals try opt_val_ty_subst
  opt_cases_val
  all_goals try simp only [Clif.Val.ty, Clif.Val.bits] at *
  all_goals rule_iflets_c [tyBits_fixed, tyMask_ofClif, tyMask_ofClif_i128, Rust.tyUmax,
    panics_throw_bind, except_throw_bind, toExt_throw, Isle.Interp.bindAll,
    Isle.Interp.matchAllN.eq_1, Isle.Interp.matchAllN.eq_2, Isle.Interp.matchArgsN.eq_1,
    imm64Masked_i128]))

set_option hygiene false in
macro "rule_shift_extend_bits" : tactic => `(tactic| (
  all_goals try simp (disch := first | assumption | omega) only [asU64_imm64OfBits,
    beq_true, decide_eq_true_eq, beq_iff_eq, shift_width_diff, Int.natCast_inj, Int.ofNat_lt, Int.ofNat_le] at *
  all_goals try simp only [Clif.Sem.shift, Clif.Sem.ishl, Clif.Sem.sshr, Clif.Sem.uextend, Clif.Sem.sextend, Clif.Val.bits, Clif.Val.ty,
    Clif.Sem.shiftAmt, Option.some.injEq] at *
  all_goals subst_vars
  all_goals first | apply some_val_congr | apply val_congr))

end Opt.Proof
