import FV.Clif.FSem

/-!
# Permitted scalar `fma` results with NaN sign choice

Pinned Cranelift `cranelift/docs/ir.md` ("Floating point types") permits either sign on
an arithmetic NaN. This model adds just that choice to the existing deterministic `fma`:
the payload, including the canonical payload when required, is unchanged. The choice is
at the operation, not at a later use. A selected result is an ordinary concrete bit
pattern; `fneg`, `fcopysign`, bitcasts, stores, etc. do not receive any new permission.
The deterministic interpreter still uses `fma`.
-/

namespace Clif.FSem

open IEEE

/-- A permitted concrete result of scalar `fma`, allowing only the documented NaN sign choice
beyond the deterministic representative. -/
def FmaResult (f : Fmt) (x y z r : Bits f) : Prop :=
  r = fma f x y z ∨ (isQNaN f (fma f x y z) = true ∧ r = neg f (fma f x y z))

theorem fmaResult_refl (f : Fmt) (x y z : Bits f) : FmaResult f x y z (fma f x y z) :=
  .inl rfl

private theorem signOf_neg (f : Fmt) (x : Bits f) : signOf f (neg f x) = !signOf f x := by
  have h : 1 + f.E + f.F - 1 = f.E + f.F := by omega
  have hb : f.E + f.F < 1 + f.E + f.F := by omega
  have msb (v : Bits f) : signOf f v = v.msb := by rw [signOf, BitVec.msb_eq_decide, h]
  simp only [msb, neg, BitVec.msb_eq_getLsbD_last, h, BitVec.getLsbD_xor,
    BitVec.getLsbD_ofNat, hb, decide_true, Bool.true_and, Nat.testBit_two_pow_self, Bool.xor_true]

private theorem expOf_neg (f : Fmt) (x : Bits f) : expOf f (neg f x) = expOf f x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < f.E
  · have hn : f.E + f.F ≠ i + f.F := by omega
    simp [expOf, Nat.testBit_div_two_pow, BitVec.testBit_toNat, neg, hi, Nat.testBit_two_pow_of_ne hn]
  · simp [expOf, hi]

private theorem fracOf_neg (f : Fmt) (x : Bits f) : fracOf f (neg f x) = fracOf f x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < f.F
  · have hn : f.E + f.F ≠ i := by omega
    simp [fracOf, BitVec.testBit_toNat, neg, hi, Nat.testBit_two_pow_of_ne hn]
  · simp [fracOf, hi]

/-- Both allowed results have the same fraction bits, including the NaN payload. -/
theorem FmaResult.fracOf_eq {f : Fmt} {x y z r : Bits f} (h : FmaResult f x y z r) :
    fracOf f r = fracOf f (fma f x y z) := by
  rcases h with rfl | ⟨_, rfl⟩
  · rfl
  · exact fracOf_neg ..

private theorem unpack_neg (f : Fmt) (x : Bits f) {t s m e}
    (h : unpack f x = (t, s, m, e)) : unpack f (neg f x) = (t, !s, m, e) := by
  simp only [unpack] at h
  simp only [unpack, signOf_neg, expOf_neg, fracOf_neg]
  by_cases he0 : expOf f x = 0
  · by_cases hf0 : fracOf f x = 0 <;>
      simp only [he0, hf0, ite_true, ite_false] at h ⊢ <;> cases h <;> rfl
  · by_cases he : expOf f x = f.expOnes
    · have hon : f.expOnes ≠ 0 := he ▸ he0
      by_cases hf0 : fracOf f x = 0
      · simp only [he, hon, hf0, ite_true, ite_false] at h ⊢; cases h; rfl
      · by_cases hq : 2 ^ (f.F - 1) ≤ fracOf f x <;>
          simp only [he, hon, hf0, hq, ite_true, ite_false] at h ⊢ <;> cases h <;> rfl
    · simp only [he0, he, ite_false] at h ⊢; cases h; rfl

private theorem neg_neg (f : Fmt) (x : Bits f) : neg f (neg f x) = x := by
  simp [neg, BitVec.xor_assoc]

private theorem processNaN_neg (f : Fmt) (hf : 0 < f.F) (t : FPType) (x : Bits f) :
    processNaN f t (neg f x) = neg f (processNaN f t x) := by
  unfold processNaN
  split
  · apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [neg, BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
    by_cases hi : f.E + f.F = i
    · have hq : f.F - 1 ≠ i := by omega
      simp [hq]
    · simp [hi]
  · rfl

private theorem unpack_qnan_of_fields (f : Fmt) (x : Bits f) (he : expOf f x = f.expOnes)
    (he0 : f.expOnes ≠ 0) (hf : 2 ^ (f.F - 1) ≤ fracOf f x) : isQNaN f x = true := by
  have hf0 : fracOf f x ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hf)
  simp [isQNaN, typeOf, unpack, he, he0, hf0, hf]

private theorem quietened_snan {f : Fmt} (hf : 0 < f.F) {x : Bits f}
    (ht : typeOf f x = .snan) : isQNaN f (processNaN f .snan x) = true := by
  have he : expOf f x = f.expOnes ∧ f.expOnes ≠ 0 := by
    by_cases h0 : expOf f x = 0
    · by_cases hf0 : fracOf f x = 0 <;> simp [typeOf, unpack, h0, hf0] at ht
    by_cases he : expOf f x = f.expOnes
    · exact ⟨he, he ▸ h0⟩
    · simp [typeOf, unpack, h0, he] at ht
  let q := x ||| BitVec.ofNat f.N (2 ^ (f.F - 1))
  have hqExp : expOf f q = expOf f x := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hn : f.F - 1 ≠ i + f.F := by omega
    simp [q, expOf, Nat.testBit_div_two_pow, BitVec.testBit_toNat, Nat.testBit_two_pow_of_ne hn]
  have hqFrac : 2 ^ (f.F - 1) ≤ fracOf f q := by
    apply Nat.le_of_testBit
    intro i hi
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
    subst i
    simp [q, fracOf, BitVec.testBit_toNat, Nat.testBit_two_pow_self,
      show f.F - 1 < f.F by omega, show f.F - 1 < 1 + f.E + f.F by omega]
  simpa only [q, processNaN, eq_self, ite_true] using
    unpack_qnan_of_fields f q (hqExp.trans he.1) he.2 hqFrac

private theorem processed_qnan {f : Fmt} (hf : 0 < f.F) {t : FPType} {x : Bits f}
    (ht : typeOf f x = t) (hn : t = .snan ∨ t = .qnan) :
    isQNaN f (processNaN f t x) = true := by
  rcases hn with rfl | rfl
  · exact quietened_snan hf ht
  · simp [processNaN, isQNaN, ht]

/-- Moving the negation from the second multiplicand to the first preserves the exact
non-NaN result (including zero's sign) and can only change the sign of a quiet NaN.
The addend is arbitrary; in particular it may itself have been negated. -/
theorem fmaResult_negY (f : Fmt) (hf : 0 < f.F) (x y z : Bits f) :
    FmaResult f x (neg f y) z (fma f (neg f x) y z) := by
  rcases hz : unpack f z with ⟨tz, sz, mz, ez⟩
  rcases hx : unpack f x with ⟨tx, sx, mx, ex⟩
  rcases hy : unpack f y with ⟨ty, sy, my, ey⟩
  have hx' := unpack_neg f x hx
  have hy' := unpack_neg f y hy
  have htx : typeOf f x = tx := by simp [typeOf, hx]
  have hty' : typeOf f (neg f y) = ty := by simp [typeOf, hy']
  unfold FmaResult fma mulAdd
  simp only [hz, hx, hy, hx', hy', Bool.not_bne, Bool.bne_not]
  by_cases hinvalid : tz = .qnan ∧ ((tx = .infinity ∧ ty = .zero) ∨ (tx = .zero ∧ ty = .infinity))
  · simp [hinvalid]
  · simp only [hinvalid, ite_false, processNaNs3]
    by_cases hzs : tz = .snan
    · simp [hzs]
    have flipX (hn : tx = .snan ∨ tx = .qnan) :
        isQNaN f (processNaN f tx x) = true ∧
          processNaN f tx (neg f x) = neg f (processNaN f tx x) :=
      ⟨processed_qnan hf htx hn, processNaN_neg f hf tx x⟩
    have flipY (hn : ty = .snan ∨ ty = .qnan) :
        isQNaN f (processNaN f ty (neg f y)) = true ∧
          processNaN f ty y = neg f (processNaN f ty (neg f y)) := by
      refine ⟨processed_qnan hf hty' hn, ?_⟩
      rw [processNaN_neg f hf, neg_neg]
    by_cases hxs : tx = .snan
    · simp only [hzs, hxs, ite_false, ite_true]
      exact .inr (hxs ▸ flipX (.inl hxs))
    by_cases hys : ty = .snan
    · simp only [hzs, hxs, hys, ite_false, ite_true]
      exact .inr (hys ▸ flipY (.inl hys))
    by_cases hzq : tz = .qnan
    · simp [hxs, hys, hzq]
    by_cases hxq : tx = .qnan
    · simp only [hzs, hys, hzq, hxq, reduceCtorEq, ite_false, ite_true]
      exact .inr (hxq ▸ flipX (.inr hxq))
    by_cases hyq : ty = .qnan
    · simp only [hzs, hxs, hzq, hxq, hyq, reduceCtorEq, ite_false, ite_true]
      exact .inr (hyq ▸ flipY (.inr hyq))
    · simp [hzs, hxs, hys, hzq, hxq, hyq]

end Clif.FSem
