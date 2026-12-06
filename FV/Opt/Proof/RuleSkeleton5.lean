import FV.Opt.Proof.RuleInfraDivEval
import FV.Opt.Proof.RuleInfraDivConst
import FV.Opt.Proof.RuleInfraEval
import FV.Opt.Proof.RuleInfraDivSigned

/-!
# `simplify_skeleton` rules: signed division by a constant via magic numbers

`arithmetic.isle` 122, 125, 165, 168 replace `sdiv`/`srem` by a 32/64-bit constant whose absolute
value is not a power of two with Cranelift's signed `div_const` sequence
(`apply_div_const_magic_s32`/`_s64`, `prelude_opt.isle`): `q1 = smulhi x m`, the fix-up
`q2 = q1 + x` (`d > 0`, `m < 0`) / `q1 - x` (`d < 0`, `m > 0`) / `q1`, `q3 = q2 >>ₛ s`,
`qf = q3 + (q3 >>> (w - 1))`, and for `srem` `x - qf * d`. The magic numbers are
`DivConst.magicS_spec` (`FV/Opt/Proof/RuleInfraDivConst.lean`), wrapped as `sdc_magicS` for the
facts the rules check.

The template mirrors the unsigned one (`RuleSkeleton3`): the magic numbers are generalized, the
right-hand side is evaluated with their facts and the `iconst_s` range checks (`sdc_iconst_s32`/
`sdc_iconst_s64`), split per sign of the divisor and of the multiplier (which fix-up rule fires;
the evaluation prefix is shared, `sdc_eval`), and the bit-level goal is closed through `toInt`:
`sdc_smulhi_toInt` (floor of the double-width product), `BitVec.toInt_sshiftRight` (floor shift),
`sdc_sign_fix` (the sign correction), `BitVec.toInt_sdiv_of_ne_or_ne` (the divisor is not `-1`)
and `sdc_srem_of_sdiv`.

The right-hand side is evaluated with `opt_eval_head` (`RuleInfraEval.lean`; each evaluation is
~500 interpreter steps).

The divisor's `toInt` appears at two widths (`Ty.i64.width` from the matched immediate, `64` in
the magic numbers' argument); the facts about it are stated at both.
-/

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Opt.Proof

open Isle Isle.Opt Isle.Interp Clif

/-! ## Rules -/

/-- Phase 3 with extra rewrite facts, then the result destructured (`skel_rhs_dc`). -/
syntax "sdc_rhs" ("[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
  Lean.Parser.Tactic.simpLemma),* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| sdc_rhs [$ts,*]) => `(tactic| (
      try opt_eval_head hev [$ts,*]
      repeat' (first
        | (rw [Isle.Interp.matchAll.eq_2] at hev; opt_eval_head hev [$ts,*])
        | (rw [Isle.Interp.matchAll.eq_1] at hev; opt_eval_head hev [$ts,*])
        | (split at hev <;> try opt_norm_head hev [$ts,*]))
      all_goals (try simp only [Option.map_eq_some_iff, Option.map_eq_none_iff] at *)
      opt_destruct
      all_goals subst_vars
      all_goals (
        simp only [Except.ok.injEq, Prod.mk.injEq] at hev
        obtain ⟨rfl, rfl, rfl⟩ := hev
        simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hw <;>
        subst hw)
      all_goals opt_types))

/-- Phase 3 without case splits: evaluate as far as the given facts decide (the shared prefix of
the sign cases). -/
syntax "sdc_eval" ("[" (Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpErase <|>
  Lean.Parser.Tactic.simpLemma),* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| sdc_eval [$ts,*]) => `(tactic| (
      try opt_eval_head hev [$ts,*]
      repeat' (first
        | (rw [Isle.Interp.matchAll.eq_2] at hev; opt_eval_head hev [$ts,*])
        | (rw [Isle.Interp.matchAll.eq_1] at hev; opt_eval_head hev [$ts,*]))))

set_option hygiene false in
/-- Phase 4 for a signed `div` replaced by the magic sequence: no trap (the divisor is neither `0`
nor `-1`), then the value goal, left to the caller. -/
macro "sdc_div" : tactic => `(tactic| (
  skel_good
  apply skel_div_rwv (hle4 _ _ (by opt_den)) (hle4 _ _ (by opt_den))
  intro a b ha hb
  opt_destruct
  all_goals subst_vars
  skel_imm
  refine ⟨?_, ?_⟩
  · simp only [divOk]
    simp [sdc_ne_zero hdz, sdc_ne_allOnes (by decide) hn1]
  simp only [divVal]
  apply hle4
  try dsimp only
  apply GraphOk.make_val hG (by opt_P)
  divc_node))

set_option hygiene false in
/-- The value goal: `sdc_sdiv_seq` with the `q2` of the case (`sdc_q2_add`/`sub`/`none`), under
`sdc_srem_seq` for `srem`. `it` is the immediate lemma of the width. -/
macro "sdc_fin " w:num it:ident : tactic => `(tactic| (
  apply val_congr
  obtain ⟨r1, r2, hc⟩ := hcorr (BitVec.toInt (n := $w) a)
    (sdc_toInt_range (w := $w) (by decide) a).1 (sdc_toInt_range (w := $w) (by decide) a).2
  simp only [hd0, hd1, hm, true_and, and_true, false_and, and_false, ↓reduceIte] at r1 r2 hc
  have hq := fun (q2 : BitVec _) (hq2 : q2.toInt = _) =>
    sdc_sdiv_seq (a := a) (b := dv) (by decide) ($it hsc) hs (by exact $it hC)
      (sdc_ne_neg_one (by decide) hn1) hq2 hc
  first
    | (rw [sdc_srem_of_sdiv (by decide) _ _ (sdc_ne_neg_one (by decide) hn1)]
       refine sdc_srem_seq (by exact $it hdc) (hq _ ?_)
       first
         | exact sdc_q2_add (by decide) ($it hmc) r1 r2
         | exact sdc_q2_sub (by decide) ($it hmc) r1 r2
         | exact sdc_q2_none (by decide) ($it hmc))
    | (refine hq _ ?_
       first
         | exact sdc_q2_add (by decide) ($it hmc) r1 r2
         | exact sdc_q2_sub (by decide) ($it hmc) r1 r2
         | exact sdc_q2_none (by decide) ($it hmc))))

set_option hygiene false in
/-- Phases 3-4 of the signed rules at width `w` (`ic` the `iconst_s` range lemma, `it` the
immediate lemma, `c` the sign-bit shift `w - 1`), after the left-hand side: the divisor `dv` with
the facts `hnz`, `hc1`, `hc2` of `i64_extract_non_zero` and `i64_is_any_sign_power_of_two`. The
magic numbers come from `sdc_magicS`; per sign of `dv` and of the multiplier (the fix-up rule of
`apply_div_const_magic_*_add_sub` that fires) the right-hand side is evaluated and closed by
`sdc_fin`. -/
macro "sdc_rest " w:num ic:ident it:ident c:num : tactic => `(tactic| (
  obtain ⟨hb1, hb2⟩ := sdc_toInt_range (w := $w) (by decide) dv
  have hdz : dv.toInt ≠ 0 := by simp at hnz; exact hnz
  have hn1 : dv.toInt ≠ -1 := sdc_ne_neg_one_of (by simp at hc2; exact hc2)
  obtain ⟨m, s, hmag, hm1, hm2, hs, hcorr⟩ := sdc_magicS (w := $w) (d := BitVec.toInt (n := $w) dv)
    (by decide) (by decide) hb1 hb2 hdz (by simp at hc1; exact hc1) (by simp at hc2; exact hc2)
  have hmc := $ic m (by simpa using hm1) (by simpa using hm2)
  have hsc := $ic (s : Int) (by omega) (by omega)
  have hC := $ic $c (by omega) (by omega)
  have hdc := $ic dv.toInt (by have h := hb1; simp at h ⊢; exact h)
    (by have h := hb2; simp at h ⊢; exact h)
  have hdc' := $ic (BitVec.toInt (n := $w) dv) (by simpa using hb1) (by simpa using hb2)
  have hsu : Rust.asU32 (s : Int) = (s : Int) := by
    simp only [Rust.asU32, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  sdc_eval [hmag, hmc, hsc, hC, hdc, hdc', hsu, beq_self_eq_true, Ty.width, gt_iff_lt,
    Nat.reduceBEq, divc_true_beq_true, divc_false_beq_true]
  -- Derive the sign cases from the nonzero fact directly. Transport to the
  -- literal-width presentation by definitional equality, not omega atom matching.
  rcases (show (0 < BitVec.toInt (n := $w) dv ∧ ¬ BitVec.toInt (n := $w) dv < 0 ∧
      0 < dv.toInt ∧ ¬ dv.toInt < 0) ∨ (BitVec.toInt (n := $w) dv < 0 ∧
      ¬ 0 < BitVec.toInt (n := $w) dv ∧ dv.toInt < 0 ∧ ¬ 0 < dv.toInt) from
        (Int.lt_or_gt_of_ne hdz).elim
          (fun hneg => Or.inr ⟨hneg, Int.lt_asymm hneg, hneg, Int.lt_asymm hneg⟩)
          (fun hpos => Or.inl ⟨hpos, Int.lt_asymm hpos, hpos, Int.lt_asymm hpos⟩)) with
    ⟨hd0, hd1, hd0w, hd1w⟩ | ⟨hd0, hd1, hd0w, hd1w⟩
  · sdc_eval [hmag, hd0, hd1, hd0w, hd1w, hmc, hsc, hC, hdc, hdc', hsu, beq_self_eq_true,
      Ty.width, gt_iff_lt, Nat.reduceBEq, divc_true_beq_true, divc_false_beq_true]
    rcases (show m < 0 ∨ ¬ m < 0 by omega) with hm | hm
    all_goals (
      sdc_rhs [hmag, hd0, hd1, hd0w, hd1w, hm, hmc, hsc, hC, hdc, hdc', hsu, beq_self_eq_true,
        Ty.width, gt_iff_lt, Nat.reduceBEq, divc_true_beq_true, divc_false_beq_true]
      all_goals sdc_div
      all_goals sdc_fin $w $it)
  · sdc_eval [hmag, hd0, hd1, hd0w, hd1w, hmc, hsc, hC, hdc, hdc', hsu, beq_self_eq_true,
      Ty.width, gt_iff_lt, Nat.reduceBEq, divc_true_beq_true, divc_false_beq_true]
    rcases (show 0 < m ∨ ¬ 0 < m by omega) with hm | hm
    all_goals (
      sdc_rhs [hmag, hd0, hd1, hd0w, hd1w, hm, hmc, hsc, hC, hdc, hdc', hsu, beq_self_eq_true,
        Ty.width, gt_iff_lt, Nat.reduceBEq, divc_true_beq_true, divc_false_beq_true]
      all_goals sdc_div
      all_goals sdc_fin $w $it)))

open Lean Elab Tactic in
/-- Run a tactic without recording info trees. Lean keeps every command's info tree (each
intermediate goal of every tactic step) until the module is done; for these long evaluations
that is several GB per theorem. -/
elab "sdc_noinfo " t:tacticSeq : tactic => withEnableInfoTree false (evalTactic t)

set_option hygiene false in
/-- The signed template at width 64. -/
macro "skel_auto_dcs64 " r:ident : tactic => `(tactic| (
  skel_intro $r
  rule_lhs hG
  skel_reads
  rule_lhs hG
  all_goals (skel_rule_iflets; skel_iflets)
  all_goals skel_imm
  all_goals (try (simp at *; done))
  rename_i dv _ _ _ _ _ hnz hc1 hc2
  sdc_rest 64 sdc_iconst_s64 sdc_imm_toInt64 63))

set_option hygiene false in
/-- The signed template at width 32 (the extra `inI32` fact of `i32_from_i64` is dropped). -/
macro "skel_auto_dcs32 " r:ident : tactic => `(tactic| (
  skel_intro $r
  rule_lhs hG
  skel_reads
  rule_lhs hG
  all_goals (skel_rule_iflets; skel_iflets)
  all_goals skel_imm
  all_goals (try (simp at *; done))
  rename_i dv _ _ _ _ _ hnz _ hc1 hc2
  sdc_rest 32 sdc_iconst_s32 sdc_imm_toInt32 31))

set_option maxHeartbeats 64000000 in
theorem ok_rule_arithmetic_122 {p : Isle.Program} (hd : Data p) :
    SkelRuleOk p rule_arithmetic_122 := by
  sdc_noinfo skel_auto_dcs32 rule_arithmetic_122

set_option maxHeartbeats 64000000 in
theorem ok_rule_arithmetic_125 {p : Isle.Program} (hd : Data p) :
    SkelRuleOk p rule_arithmetic_125 := by
  sdc_noinfo skel_auto_dcs64 rule_arithmetic_125

set_option maxHeartbeats 64000000 in
theorem ok_rule_arithmetic_165 {p : Isle.Program} (hd : Data p) :
    SkelRuleOk p rule_arithmetic_165 := by
  sdc_noinfo skel_auto_dcs32 rule_arithmetic_165

set_option maxHeartbeats 64000000 in
theorem ok_rule_arithmetic_168 {p : Isle.Program} (hd : Data p) :
    SkelRuleOk p rule_arithmetic_168 := by
  sdc_noinfo skel_auto_dcs64 rule_arithmetic_168

/-! ## Non-vacuity

The small-width examples inhabit the arithmetic helpers' premises, including signed minima
and both correction directions. The final examples inhabit the actual signed-rule guards
at both production widths and distinguish all four divisor/multiplier sign branches.
End-to-end rule firing is exercised by the optimizer smoke, rather than evaluating the
generated interpreter inside a proof.
-/

example : (2 : Int) ^ 4 = ((2 ^ 4 : Nat) : Int) := sdc_two_pow_int 4

example : (2 : Int) ^ 4 = 2 * 2 ^ (4 - 1) := sdc_two_pow_half (by decide)

example : -2 ^ (4 - 1) ≤ (8#4).toInt ∧ (8#4).toInt < 2 ^ (4 - 1) :=
  sdc_toInt_range (by decide) _

example : -(8 * 8 : Int) ≤ (-8) * 7 ∧ (-8 : Int) * 7 ≤ 8 * 8 :=
  sdc_mul_range (by decide) (by decide) (by decide) (by decide)

example : (-8 : Int).bmod (2 ^ 4) = -8 :=
  sdc_bmod_of_range (w := 4) (by decide) (by decide) (by decide)

example : (8#4).toInt.bmod (2 ^ 4) = (8#4).toInt :=
  sdc_toInt_bmod_self (by decide) _

example : (192#8).extractLsb' 4 4 = BitVec.ofInt 4 ((192#8).toInt / 2 ^ 4) :=
  sdc_extract_hi_eq _

example : Sem.smulhi (8#4) (7#4) = BitVec.ofInt 4 ((8#4).toInt * (7#4).toInt / 2 ^ 4) :=
  sdc_smulhi_eq (by decide) _ _

example : (Sem.smulhi (8#4) (7#4)).toInt = (8#4).toInt * (7#4).toInt / 2 ^ 4 :=
  sdc_smulhi_toInt (by decide) _ _

example : ((8#4) + (8#4) >>> 3).toInt =
    (8#4).toInt + if (8#4).toInt < 0 then 1 else 0 :=
  sdc_sign_fix (by decide) _

example : (8#4).sdiv (3#4) = (10#4).sshiftRight 1 + ((10#4).sshiftRight 1) >>> 3 :=
  sdc_sdiv_of_q2 (by decide) (by decide) (by decide)

example : (8#4).srem (3#4) = (8#4) - (8#4).sdiv (3#4) * (3#4) :=
  sdc_srem_of_sdiv (by decide) _ _ (by decide)

example : Rust.asU64 7 = 7 := sdc_asU64_of (by decide) (by decide)

example : Rust.asU64 (Rust.asI64 (2 ^ 64 - 1)) = 2 ^ 64 - 1 :=
  sdc_asU64_asI64_of (by decide) (by decide)

example : Rust.sext 64 (Rust.asI64 (Rust.band64 (Rust.asU64 (-7)) (2 ^ 64 - 1))) = -7 :=
  sdc_iconst_s64 _ (by decide) (by decide)

example : Rust.sext 32 (Rust.asI64 (Rust.band64 (Rust.asU64 (-7)) (2 ^ 32 - 1))) = -7 :=
  sdc_iconst_s32 _ (by decide) (by decide)

example : (BitVec.ofInt 64 (Rust.asI64 (-7))).toInt = -7 :=
  sdc_imm_toInt64 (by decide)

example : (BitVec.ofInt 32 (Rust.asI64 (-7))).toInt = -7 :=
  sdc_imm_toInt32 (by decide)

example : (3#4).toNat = 3 := sdc_toNat_of_toInt (by decide)

example : Sem.shiftAmt 4 (3#4) = 3 := sdc_shift (by decide) (by decide)

example : (8#4).sdiv (3#4) =
    Sem.binary .iadd (Sem.sshr (10#4) (1#4)) (Sem.ushr (Sem.sshr (10#4) (1#4)) (3#4)) :=
  sdc_sdiv_seq (s := 1) (Q := -6) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

example : (Sem.binary .smulhi (8#4) (7#4)).toInt = (8#4).toInt * 7 / 2 ^ 4 :=
  sdc_q2_none (by decide) (by decide)

example : (Sem.binary .iadd (Sem.binary .smulhi (8#4) (9#4)) (8#4)).toInt =
    (8#4).toInt * (-7) / 2 ^ 4 + (8#4).toInt :=
  sdc_q2_add (by decide) (by decide) (by decide) (by decide)

example : (Sem.binary .isub (Sem.binary .smulhi (8#4) (7#4)) (8#4)).toInt =
    (8#4).toInt * 7 / 2 ^ 4 - (8#4).toInt :=
  sdc_q2_sub (by decide) (by decide) (by decide) (by decide)

example : (8#4) - (8#4).sdiv (3#4) * (3#4) =
    Sem.binary .isub (8#4) (Sem.binary .imul (14#4) (3#4)) :=
  sdc_srem_seq (by decide) (by decide)

example : (-7 : Int) ≠ -1 := sdc_ne_neg_one_of (by decide)

example : (9#4) ≠ BitVec.allOnes 4 := sdc_ne_allOnes (by decide) (by decide)

example : (9#4) ≠ -1#4 := sdc_ne_neg_one (by decide) (by decide)

example : (9#4) ≠ 0#4 := sdc_ne_zero (by decide)

/-- The nonzero, representability and two non-power-of-two guards are simultaneously
satisfiable for each production width and each sign/correction fixture. -/
example : ∀ w ∈ [32, 64], ∀ d ∈ ([3, 7, 15, -3, -5, -7, -15] : List Int),
    3 ≤ w ∧ w ≤ 64 ∧ -2 ^ (w - 1) ≤ d ∧ d < 2 ^ (w - 1) ∧ d ≠ 0 ∧
    Rust.isPow2 (Rust.asU64 d) = false ∧
    Rust.isPow2 (Rust.asU64 (Rust.asI64 (-d))) = false := by decide +kernel

/-- `sdc_magicS` applies to real positive and negative divisors, not only hypothetical
magic constants. Its correction equation holds for every dividend in the signed range. -/
example : ∃ (m : Int) (s : Nat), Rust.magicS 32 7 = (m, (s : Int)) ∧ s < 32 := by
  obtain ⟨m, s, hm, _, _, hs, _⟩ :=
    sdc_magicS (w := 32) (d := 7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨m, s, hm, hs⟩

example : ∃ (m : Int) (s : Nat), Rust.magicS 64 (-7) = (m, (s : Int)) ∧ s < 64 := by
  obtain ⟨m, s, hm, _, _, hs, _⟩ :=
    sdc_magicS (w := 64) (d := -7) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  exact ⟨m, s, hm, hs⟩

/-- Positive divisor: the multiplier can require adding the dividend or no correction. -/
example : (Rust.magicS 32 7).1 < 0 ∧ 0 < (Rust.magicS 32 3).1 ∧
    (Rust.magicS 64 15).1 < 0 ∧ 0 < (Rust.magicS 64 3).1 := by decide +kernel

/-- Negative divisor: the multiplier can require subtracting the dividend or no correction. -/
example : 0 < (Rust.magicS 32 (-3)).1 ∧ (Rust.magicS 32 (-5)).1 < 0 ∧
    0 < (Rust.magicS 64 (-3)).1 ∧ (Rust.magicS 64 (-5)).1 < 0 := by decide +kernel

end Opt.Proof
