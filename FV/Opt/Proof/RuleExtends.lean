import FV.Opt.Proof.RuleExtEmbed
import FV.Opt.Proof.RuleScalarWidth
import FV.Opt.Proof.RuleShiftsConstSem

/-!
# `opts/extends.isle`: proven `simplify` rules

Each rule by the template that closes it (`RuleAuto.lean`, `RuleBitopsEmbed.lean`,
`RuleExtEmbed.lean`); a `first` chain lists the templates the rule was checked against, in order.
-/

set_option linter.unusedSimpArgs false

namespace Opt.Proof

open Isle Isle.Opt

set_option maxHeartbeats 4000000
set_option Elab.async false

set_option hygiene false in
local macro "rule_ext_mask " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_lhs hG
  all_goals (try opt_val_ty_subst)
  opt_cases_val
  all_goals try simp only [Clif.Val.ty, Clif.Val.bits] at *
  all_goals obtain ⟨hn128, hnVec⟩ := narrow_scalar (by assumption) (by assumption) (by assumption)
  all_goals rule_iflets_c [tyMask_ofClif, tyMask_ofClif_i128, Rust.tyUmax, panics_throw_bind,
    except_throw_bind, toExt_throw]
  all_goals (rule_rhs_x []; opt_some_subst; rule_finish_x)))


/-- `extends.isle:2`. -/
theorem ok_rule_extends_2 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_2 := by
  first | rule_auto rule_extends_2 | rule_auto_b rule_extends_2 | rule_auto_i rule_extends_2 | rule_auto_z rule_extends_2

/-- `extends.isle:4`. -/
theorem ok_rule_extends_4 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_4 := by
  first | rule_auto rule_extends_4 | rule_auto_b rule_extends_4 | rule_auto_i rule_extends_4 | rule_auto_z rule_extends_4

/-- `extends.isle:8`. -/
theorem ok_rule_extends_8 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_8 := by
  first | rule_auto rule_extends_8 | rule_auto_b rule_extends_8 | rule_auto_i rule_extends_8 | rule_auto_z rule_extends_8

/-- `extends.isle:12`. -/
theorem ok_rule_extends_12 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_12 := by
  first | rule_auto rule_extends_12 | rule_auto_b rule_extends_12 | rule_auto_i rule_extends_12 | rule_auto_z rule_extends_12

/-- `extends.isle:17`. -/
theorem ok_rule_extends_17 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_17 := by
  rule_ext_mask rule_extends_17

/-- `extends.isle:23`. -/
theorem ok_rule_extends_23 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_23 := by
  rule_ext_mask rule_extends_23

/-- `extends.isle:28`. -/
theorem ok_rule_extends_28 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_28 := by
  first | rule_auto rule_extends_28 | rule_auto_b rule_extends_28 | rule_auto_i rule_extends_28 | rule_auto_z rule_extends_28

/-- `extends.isle:33`. -/
theorem ok_rule_extends_33 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_33 := by
  first | rule_auto rule_extends_33 | rule_auto_b rule_extends_33 | rule_auto_i rule_extends_33 | rule_auto_z rule_extends_33

/-- `extends.isle:50`. -/
theorem ok_rule_extends_50 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_50 := by
  first | rule_auto rule_extends_50 | rule_auto_b rule_extends_50 | rule_auto_i rule_extends_50 | rule_auto_z rule_extends_50

/-- `extends.isle:51`. -/
theorem ok_rule_extends_51 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_51 := by
  first | rule_auto rule_extends_51 | rule_auto_b rule_extends_51 | rule_auto_i rule_extends_51 | rule_auto_z rule_extends_51

private theorem truncate_signExtend {a b c : Nat} (x : BitVec a) (h : c ≤ b) :
    (x.signExtend b).setWidth c = x.signExtend c := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
  simp only [hi, show i < b by omega, decide_true, Bool.true_and]

private theorem truncate_signExtend_small {a b c : Nat} (x : BitVec a) (hb : c ≤ b) (ha : c ≤ a) :
    (x.signExtend b).setWidth c = x.setWidth c :=
  (truncate_signExtend x hb).trans (BitVec.signExtend_eq_setWidth_of_le x ha)

set_option hygiene false in
local macro "rule_reduce_extend " r:ident : tactic => `(tactic| (
  rule_intro $r
  rule_lhs hG
  all_goals try opt_val_ty_subst
  opt_cases_val
  all_goals try simp only [Clif.Val.ty, Clif.Val.bits] at *
  all_goals rule_iflets_c [tyBits_fixed, bits_fixed]
  all_goals (rule_rhs_x []; opt_some_subst)
  all_goals (apply GraphOk.make_val hG (by opt_P); opt_node)
  all_goals try simp only [Clif.Val.ty, Clif.Val.bits, bits_fixed, beq_true,
    decide_eq_true_eq, Int.ofNat_lt] at *
  all_goals try (show _ < _; omega)
  all_goals try subst_vars
  all_goals first | apply some_val_congr | apply val_congr
  all_goals try simp only [Clif.Sem.ireduce, Clif.Sem.uextend, Clif.Sem.sextend] at *
  all_goals first
    | (symm; apply truncate_signExtend; omega)
    | (apply truncate_signExtend; omega)
    | (symm; apply truncate_signExtend_small <;> omega)
    | (apply truncate_signExtend_small <;> omega)
    | (symm; apply BitVec.setWidth_setWidth_of_le; omega)
    | (apply BitVec.setWidth_setWidth_of_le; omega)))

/-- `extends.isle:55`. -/
theorem ok_rule_extends_55 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_55 := by
  rule_reduce_extend rule_extends_55

/-- `extends.isle:58`. -/
theorem ok_rule_extends_58 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_58 := by
  rule_reduce_extend rule_extends_58

/-- `extends.isle:62`. -/
theorem ok_rule_extends_62 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_62 := by
  rule_reduce_extend rule_extends_62

/-- `extends.isle:65`. -/
theorem ok_rule_extends_65 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_65 := by
  rule_reduce_extend rule_extends_65

/-- `extends.isle:71`. -/
theorem ok_rule_extends_71 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_71 := by
  rule_auto_x rule_extends_71

/-- `extends.isle:73`. -/
theorem ok_rule_extends_73 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_73 := by
  first | rule_auto_xr rule_extends_73 | rule_auto_xz rule_extends_73

/-- `extends.isle:75`. -/
theorem ok_rule_extends_75 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_75 := by
  first | rule_auto_xr rule_extends_75 | rule_auto_xz rule_extends_75

/-- `extends.isle:83`. -/
theorem ok_rule_extends_83 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_83 := by
  first | rule_auto rule_extends_83 | rule_auto_b rule_extends_83 | rule_auto_i rule_extends_83 | rule_auto_z rule_extends_83

/-- `extends.isle:84`. -/
theorem ok_rule_extends_84 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_84 := by
  first | rule_auto rule_extends_84 | rule_auto_b rule_extends_84 | rule_auto_i rule_extends_84 | rule_auto_z rule_extends_84

/-- `extends.isle:86`. -/
theorem ok_rule_extends_86 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_86 := by
  rule_auto_x rule_extends_86

/-- `extends.isle:87`. -/
theorem ok_rule_extends_87 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_87 := by
  first | rule_auto_xr rule_extends_87 | rule_auto_xz rule_extends_87

/-- `extends.isle:88`. -/
theorem ok_rule_extends_88 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_88 := by
  first | rule_auto_xr rule_extends_88 | rule_auto_xz rule_extends_88

/-- `extends.isle:89`. -/
theorem ok_rule_extends_89 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_89 := by
  first | rule_auto_xr rule_extends_89 | rule_auto_xz rule_extends_89

/-- `extends.isle:90`. -/
theorem ok_rule_extends_90 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_90 := by
  first | rule_auto_xr rule_extends_90 | rule_auto_xz rule_extends_90

/-- `extends.isle:91`. -/
theorem ok_rule_extends_91 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_91 := by
  first | rule_auto_xr rule_extends_91 | rule_auto_xz rule_extends_91

/-- `extends.isle:98`. -/
theorem ok_rule_extends_98 {p : Isle.Program} (hd : Data p) : RuleOk p rule_extends_98 := by
  first | rule_auto rule_extends_98 | rule_auto_b rule_extends_98 | rule_auto_i rule_extends_98 | rule_auto_z rule_extends_98

end Opt.Proof
