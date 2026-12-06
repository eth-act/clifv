import FV.Opt.Proof.RuleInfraDivConst

set_option linter.unusedSimpArgs false
set_option Elab.async false

namespace Opt.Proof

open Isle.Opt Clif

/-! ## Arithmetic -/

theorem sdc_two_pow_int (w : Nat) : (2 : Int) ^ w = ((2 ^ w : Nat) : Int) := by push_cast; rfl

theorem sdc_two_pow_half {w : Nat} (hw : 1 ≤ w) : (2 : Int) ^ w = 2 * 2 ^ (w - 1) := by
  rw [show w = w - 1 + 1 by omega, Int.pow_succ]; simp; omega

theorem sdc_toInt_range {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    -2 ^ (w - 1) ≤ x.toInt ∧ x.toInt < 2 ^ (w - 1) := by
  have h1 := BitVec.le_toInt x
  have h2 := @BitVec.toInt_lt w x
  have h3 := sdc_two_pow_half hw
  rw [sdc_two_pow_int] at h3
  constructor <;> omega

/-- `-A² ≤ a b ≤ A²` for `|a|, |b| ≤ A`. -/
theorem sdc_mul_range {A a b : Int} (ha1 : -A ≤ a) (ha2 : a ≤ A) (hb1 : -A ≤ b) (hb2 : b ≤ A) :
    -(A * A) ≤ a * b ∧ a * b ≤ A * A := by
  have h1 : 0 ≤ (A - a) * (A - b) := Int.mul_nonneg (by omega) (by omega)
  have h2 : 0 ≤ (A + a) * (A + b) := Int.mul_nonneg (by omega) (by omega)
  have h3 : 0 ≤ (A - a) * (A + b) := Int.mul_nonneg (by omega) (by omega)
  have h4 : 0 ≤ (A + a) * (A - b) := Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at h1
  rw [Int.add_mul, Int.mul_add, Int.mul_add] at h2
  rw [Int.sub_mul, Int.mul_add, Int.mul_add] at h3
  rw [Int.add_mul, Int.mul_sub, Int.mul_sub] at h4
  have c1 := Int.mul_comm a A
  have c2 := Int.mul_comm b A
  have c3 := Int.mul_comm a b
  constructor <;> omega

theorem sdc_bmod_of_range {w : Nat} (hw : 1 ≤ w) {y : Int} (h1 : -2 ^ (w - 1) ≤ y)
    (h2 : y < 2 ^ (w - 1)) : y.bmod (2 ^ w) = y := by
  have h3 := sdc_two_pow_half hw
  rw [sdc_two_pow_int] at h3
  apply Int.bmod_eq_of_le <;> omega

theorem sdc_toInt_bmod_self {w : Nat} (hw : 1 ≤ w) (x : BitVec w) :
    x.toInt.bmod (2 ^ w) = x.toInt :=
  sdc_bmod_of_range hw (sdc_toInt_range hw x).1 (sdc_toInt_range hw x).2

/-- The high half of a double-width product (`smulhi`'s `extractLsb'`). -/
theorem sdc_extract_hi_eq {w : Nat} (z : BitVec (w + w)) :
    z.extractLsb' w w = BitVec.ofInt w (z.toInt / 2 ^ w) := by
  apply BitVec.eq_of_toNat_eq
  have hz := z.isLt
  have h2 := sdc_two_pow_int w
  have hpos : (0 : Int) < 2 ^ w := by rw [h2]; exact_mod_cast Nat.two_pow_pos w
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofInt, Nat.shiftRight_eq_div_pow,
    BitVec.toInt_eq_msb_cond]
  have e : ∀ N : Nat, ((((N : Int) / 2 ^ w) % ((2 ^ w : Nat) : Int)).toNat) = N / 2 ^ w % 2 ^ w := by
    intro N
    rw [h2, ← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast]
  split
  · have hc : (z.toNat : Int) - ((2 ^ (w + w) : Nat) : Int) =
        (z.toNat : Int) + (-(2 ^ w : Int)) * 2 ^ w := by
      rw [Nat.pow_add, Int.natCast_mul, ← h2, Int.neg_mul]; omega
    rw [hc, Int.add_mul_ediv_right _ _ (by omega)]
    have hd : (z.toNat : Int) / 2 ^ w + -(2 ^ w : Int) =
        (z.toNat : Int) / 2 ^ w + (-1) * ((2 ^ w : Nat) : Int) := by rw [← h2]; omega
    rw [hd, Int.add_mul_emod_self_right, e]
  · exact e _

theorem sdc_smulhi_eq {w : Nat} (hw : 1 ≤ w) (x y : BitVec w) :
    Sem.smulhi x y = BitVec.ofInt w (x.toInt * y.toInt / 2 ^ w) := by
  unfold Sem.smulhi
  rw [sdc_extract_hi_eq, BitVec.toInt_mul, BitVec.toInt_signExtend, BitVec.toInt_signExtend,
    Nat.min_eq_right (Nat.le_add_left w w), sdc_toInt_bmod_self hw, sdc_toInt_bmod_self hw]
  congr 2
  obtain ⟨h1, h2⟩ := sdc_toInt_range hw x
  obtain ⟨h3, h4⟩ := sdc_toInt_range hw y
  obtain ⟨r1, r2⟩ := sdc_mul_range (A := 2 ^ (w - 1)) h1 (by omega) h3 (by omega)
  have hA0 : (0 : Int) < 2 ^ (w - 1) := by rw [sdc_two_pow_int]; exact_mod_cast Nat.two_pow_pos _
  have hf := Int.mul_pos hA0 hA0
  have e : ((2 ^ (w + w) : Nat) : Int) = 4 * (2 ^ (w - 1) * 2 ^ (w - 1)) := by
    rw [← sdc_two_pow_int, ← Int.pow_add, show w + w = 2 + (w - 1 + (w - 1)) by omega, Int.pow_add]
    simp only [Int.reducePow]
  apply Int.bmod_eq_of_le <;> omega

theorem sdc_smulhi_toInt {w : Nat} (hw : 1 ≤ w) (x y : BitVec w) :
    (Sem.smulhi x y).toInt = x.toInt * y.toInt / 2 ^ w := by
  rw [sdc_smulhi_eq hw, BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := sdc_toInt_range hw x
  obtain ⟨h3, h4⟩ := sdc_toInt_range hw y
  obtain ⟨r1, r2⟩ := sdc_mul_range (A := 2 ^ (w - 1)) h1 (by omega) h3 (by omega)
  have hA := sdc_two_pow_half hw
  have hA0 : (0 : Int) < 2 ^ (w - 1) := by rw [sdc_two_pow_int]; exact_mod_cast Nat.two_pow_pos _
  have l1 : -(2 ^ (w - 1)) ≤ x.toInt * y.toInt / 2 ^ w := by
    apply Int.le_ediv_of_mul_le (by omega)
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 2 ^ (w - 1) by omega) (Int.le_of_lt hA0)
    rw [hA]; rw [Int.neg_mul, Int.mul_comm (2 ^ (w - 1)) (2 * 2 ^ (w - 1))]
    rw [Int.mul_assoc]; omega
  have l2 : x.toInt * y.toInt / 2 ^ w < 2 ^ (w - 1) := by
    apply Int.ediv_lt_of_lt_mul (by omega)
    rw [hA, Int.mul_comm (2 ^ (w - 1)) (2 * 2 ^ (w - 1)), Int.mul_assoc]
    have := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ 2 ^ (w - 1) by omega) (Int.le_of_lt hA0)
    omega
  exact sdc_bmod_of_range hw l1 l2

/-- The sign correction `q + (q >>> (w - 1))` adds one to a negative `q`. -/
theorem sdc_sign_fix {w : Nat} (hw : 2 ≤ w) (q : BitVec w) :
    (q + q >>> (w - 1)).toInt = q.toInt + if q.toInt < 0 then 1 else 0 := by
  have hq := q.isLt
  have hA := sdc_two_pow_half (w := w) (by omega)
  rw [sdc_two_pow_int, sdc_two_pow_int] at hA
  have hA' : 2 ^ w = 2 * 2 ^ (w - 1) := by exact_mod_cast hA
  have hA1 : 2 ≤ 2 ^ (w - 1) := by
    have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show 1 ≤ w - 1 by omega); simpa using this
  rw [BitVec.toInt_add, BitVec.toInt_eq_msb_cond q, BitVec.msb_eq_decide]
  have hr : (q >>> (w - 1)).toNat = q.toNat / 2 ^ (w - 1) := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  by_cases hm : 2 ^ (w - 1) ≤ q.toNat
  · have h1 : q.toNat / 2 ^ (w - 1) = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hr1 : (q >>> (w - 1)).toInt = 1 := by
      rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hr, h1]
      simp only [show ¬ 2 ^ (w - 1) ≤ 1 by omega, decide_false]; simp
    rw [hr1]
    simp only [hm, decide_true, ite_true]
    simp only [show (q.toNat : Int) - ((2 ^ w : Nat) : Int) < 0 by omega, ↓reduceIte]
    apply sdc_bmod_of_range (by omega) <;> rw [sdc_two_pow_int] <;> omega
  · have h1 : q.toNat / 2 ^ (w - 1) = 0 := Nat.div_eq_of_lt (by omega)
    have hr1 : (q >>> (w - 1)).toInt = 0 := by
      rw [BitVec.toInt_eq_msb_cond, BitVec.msb_eq_decide, hr, h1]
      simp only [show ¬ 2 ^ (w - 1) ≤ 0 by omega, decide_false]; simp
    rw [hr1]
    simp only [hm, decide_false]
    simp only [Bool.false_eq_true, ite_false]
    simp only [show ¬ ((q.toNat : Int) < 0) by omega, ↓reduceIte]
    apply sdc_bmod_of_range (by omega) <;> rw [sdc_two_pow_int] <;> omega

/-- The shift and sign correction of the signed sequence compute `x sdiv b` from `q2`. -/
theorem sdc_sdiv_of_q2 {w : Nat} (hw : 2 ≤ w) {x b q2 : BitVec w} {s : Nat}
    (hb : b ≠ -1#w)
    (h : q2.toInt / 2 ^ s + (if q2.toInt / 2 ^ s < 0 then 1 else 0) = x.toInt.tdiv b.toInt) :
    x.sdiv b = q2.sshiftRight s + (q2.sshiftRight s) >>> (w - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hb), sdc_sign_fix hw, BitVec.toInt_sshiftRight,
    Int.shiftRight_eq_div_pow, ← sdc_two_pow_int, h]

/-- `x srem b = x - (x sdiv b) * b`. -/
theorem sdc_srem_of_sdiv {w : Nat} (hw : 1 ≤ w) (x b : BitVec w) (hb : b ≠ -1#w) :
    x.srem b = x - x.sdiv b * b := by
  apply BitVec.eq_of_toInt_eq
  have e : (x - x.sdiv b * b).toInt = (x.toInt.tmod b.toInt).bmod (2 ^ w) := by
    rw [BitVec.toInt_sub, BitVec.toInt_mul, BitVec.toInt_sdiv_of_ne_or_ne _ _ (Or.inr hb),
      Int.sub_bmod_bmod, Int.tmod_def, Int.mul_comm]
  rw [e, ← BitVec.toInt_srem, sdc_toInt_bmod_self hw]

theorem sdc_asU64_of {y : Int} (h0 : 0 ≤ y) (h1 : y < 2 ^ 64) : Rust.asU64 y = y := by
  simp only [Rust.asU64, BitVec.toNat_ofInt]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.emod_eq_of_lt h0 (by simpa using h1)

theorem sdc_asU64_asI64_of {y : Int} (h0 : 0 ≤ y) (h1 : y < 2 ^ 64) :
    Rust.asU64 (Rust.asI64 y) = y := by
  simp only [Rust.asU64, Rust.asI64, BitVec.toNat_ofInt, BitVec.toInt_ofInt, Int.bmod_emod]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
  exact Int.emod_eq_of_lt h0 (by simpa using h1)

/-- The magic numbers of a signed divisor `d` (nonzero, `|d|` not a power of two, the facts
`i64_is_any_sign_power_of_two d = false` checks): `DivConst.magicS_spec`. -/
theorem sdc_magicS {w : Nat} (hw : 3 ≤ w) (hw64 : w ≤ 64) {d : Int} (hlo : -2 ^ (w - 1) ≤ d)
    (hhi : d < 2 ^ (w - 1)) (hnz : d ≠ 0) (hc1 : Rust.isPow2 (Rust.asU64 d) = false)
    (hc2 : Rust.isPow2 (Rust.asU64 (Rust.asI64 (-d))) = false) :
    ∃ (m : Int) (s : Nat), Rust.magicS w d = (m, (s : Int)) ∧ -2 ^ (w - 1) ≤ m ∧
      m < 2 ^ (w - 1) ∧ s < w ∧
      ∀ x : Int, -2 ^ (w - 1) ≤ x → x < 2 ^ (w - 1) →
        -2 ^ (w - 1) ≤ (if 0 < d ∧ m < 0 then x * m / 2 ^ w + x
            else if d < 0 ∧ 0 < m then x * m / 2 ^ w - x else x * m / 2 ^ w) ∧
        (if 0 < d ∧ m < 0 then x * m / 2 ^ w + x
            else if d < 0 ∧ 0 < m then x * m / 2 ^ w - x else x * m / 2 ^ w) < 2 ^ (w - 1) ∧
        (if 0 < d ∧ m < 0 then x * m / 2 ^ w + x
            else if d < 0 ∧ 0 < m then x * m / 2 ^ w - x else x * m / 2 ^ w) / 2 ^ s +
          (if (if 0 < d ∧ m < 0 then x * m / 2 ^ w + x
            else if d < 0 ∧ 0 < m then x * m / 2 ^ w - x else x * m / 2 ^ w) / 2 ^ s < 0
            then 1 else 0) = x.tdiv d := by
  have h63 : (2 : Int) ^ (w - 1) ≤ 2 ^ 63 := by
    rw [sdc_two_pow_int, sdc_two_pow_int]
    exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega)
  apply DivConst.magicS_spec hw hnz hlo hhi
  apply DivConst.not_pow_of_isPow2
  rcases Int.lt_or_gt_of_ne hnz with h | h
  · rw [sdc_asU64_asI64_of (by omega) (by omega)] at hc2
    rwa [show (d.natAbs : Int) = -d by omega]
  · rw [sdc_asU64_of (by omega) (by omega)] at hc1
    rwa [show (d.natAbs : Int) = d by omega]

theorem sdc_iconst_s64 (c : Int) (h1 : -2^63 ≤ c) (h2 : c < 2^63) :
    Rust.sext 64 (Rust.asI64 (Rust.band64 (Rust.asU64 c) (2 ^ 64 - 1))) = c := by
  simp only [Rust.sext, Rust.asI64, Rust.band64, Rust.asU64]
  simp
  rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Int.bmod_def]
  split <;> omega

theorem sdc_iconst_s32 (c : Int) (h1 : -2^31 ≤ c) (h2 : c < 2^31) :
    Rust.sext 32 (Rust.asI64 (Rust.band64 (Rust.asU64 c) (2 ^ 32 - 1))) = c := by
  simp only [Rust.sext, Rust.asI64, Rust.band64, Rust.asU64]
  simp
  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Int.bmod_def]
  split <;> split <;> omega

theorem sdc_imm_toInt64 {c y : Int} (h : Rust.sext 64 (Rust.asI64 y) = c) :
    (BitVec.ofInt 64 (Rust.asI64 y)).toInt = c := by
  unfold Rust.sext at h
  simp only [show 64 ≥ 64 by decide, ↓reduceIte] at h
  rw [← h, Rust.asI64, BitVec.ofInt_toInt]

theorem sdc_imm_toInt32 {c y : Int} (h : Rust.sext 32 (Rust.asI64 y) = c) :
    (BitVec.ofInt 32 (Rust.asI64 y)).toInt = c := by
  unfold Rust.sext at h
  simp only [show ¬ (32 ≥ 64) by decide, ↓reduceIte] at h
  exact h

theorem sdc_toNat_of_toInt {w : Nat} {S : BitVec w} {s : Nat} (h : S.toInt = s) : S.toNat = s := by
  have := S.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h
  split at h <;> omega

theorem sdc_shift {w : Nat} {S : BitVec w} {s : Nat} (h : S.toInt = s) (hs : s < w) :
    Sem.shiftAmt w S = s := by
  unfold Sem.shiftAmt; rw [sdc_toNat_of_toInt h, Nat.mod_eq_of_lt hs]

/-- `q3 = q2 >>ₛ s`, `q3 + (q3 >>> (w - 1))` is `a sdiv b` when `q2` is the magic product. -/
theorem sdc_sdiv_seq {w : Nat} (hw : 2 ≤ w) {a b q2 S T : BitVec w} {s : Nat} {Q : Int}
    (hS : S.toInt = s) (hs : s < w) (hT : T.toInt = ((w - 1 : Nat) : Int)) (hb : b ≠ -1#w)
    (hq2 : q2.toInt = Q)
    (h : Q / 2 ^ s + (if Q / 2 ^ s < 0 then 1 else 0) = a.toInt.tdiv b.toInt) :
    a.sdiv b = Sem.binary .iadd (Sem.sshr q2 S) (Sem.ushr (Sem.sshr q2 S) T) := by
  simp only [Sem.binary, Sem.iadd, Sem.sshr, Sem.ushr, sdc_shift hS hs, sdc_shift hT (by omega)]
  exact sdc_sdiv_of_q2 hw hb (by rw [hq2]; exact h)

theorem sdc_q2_none {w : Nat} (hw : 1 ≤ w) {a M : BitVec w} {m : Int} (hM : M.toInt = m) :
    (Sem.binary .smulhi a M).toInt = a.toInt * m / 2 ^ w := by
  simp only [Sem.binary]; rw [sdc_smulhi_toInt hw, hM]

theorem sdc_q2_add {w : Nat} (hw : 1 ≤ w) {a M : BitVec w} {m : Int} (hM : M.toInt = m)
    (r1 : -2 ^ (w - 1) ≤ a.toInt * m / 2 ^ w + a.toInt)
    (r2 : a.toInt * m / 2 ^ w + a.toInt < 2 ^ (w - 1)) :
    (Sem.binary .iadd (Sem.binary .smulhi a M) a).toInt = a.toInt * m / 2 ^ w + a.toInt := by
  simp only [Sem.binary, Sem.iadd]
  rw [BitVec.toInt_add, sdc_smulhi_toInt hw, hM]; exact sdc_bmod_of_range hw r1 r2

theorem sdc_q2_sub {w : Nat} (hw : 1 ≤ w) {a M : BitVec w} {m : Int} (hM : M.toInt = m)
    (r1 : -2 ^ (w - 1) ≤ a.toInt * m / 2 ^ w - a.toInt)
    (r2 : a.toInt * m / 2 ^ w - a.toInt < 2 ^ (w - 1)) :
    (Sem.binary .isub (Sem.binary .smulhi a M) a).toInt = a.toInt * m / 2 ^ w - a.toInt := by
  simp only [Sem.binary, Sem.isub]
  rw [BitVec.toInt_sub, sdc_smulhi_toInt hw, hM]; exact sdc_bmod_of_range hw r1 r2

/-- `a - qf * d` (`apply_div_const_magic_*_finish`, `srem`), after `sdc_srem_of_sdiv`. -/
theorem sdc_srem_seq {w : Nat} {a b qf D : BitVec w} (hD : D.toInt = b.toInt)
    (hq : a.sdiv b = qf) :
    a - a.sdiv b * b = Sem.binary .isub a (Sem.binary .imul qf D) := by
  have : D = b := BitVec.eq_of_toInt_eq hD
  subst this
  simp only [Sem.binary, Sem.isub, Sem.imul]
  rw [hq]

theorem sdc_ne_neg_one_of {d : Int} (hc2 : Rust.isPow2 (Rust.asU64 (Rust.asI64 (-d))) = false) :
    d ≠ -1 := by
  rintro rfl
  rw [sdc_asU64_asI64_of (by decide) (by decide)] at hc2
  exact DivConst.not_pow_of_isPow2 (d := 1) hc2 0 rfl

theorem sdc_ne_allOnes {w : Nat} (hw : 1 ≤ w) {b : BitVec w} (h : b.toInt ≠ -1) :
    b ≠ BitVec.allOnes w := by
  rintro rfl; apply h; rw [BitVec.toInt_allOnes]; simp; omega

theorem sdc_ne_neg_one {w : Nat} (hw : 1 ≤ w) {b : BitVec w} (h : b.toInt ≠ -1) : b ≠ -1#w := by
  rw [BitVec.neg_one_eq_allOnes]; exact sdc_ne_allOnes hw h

theorem sdc_ne_zero {w : Nat} {b : BitVec w} (h : b.toInt ≠ 0) : b ≠ 0#w := by
  rintro rfl; simp at h


end Opt.Proof
