import FV.Opt.Proof.LegalArith
import FV.E2E.Statement
import FV.Arm.Insts.Common

namespace E2E.I128Arith

inductive AddSub where
  | add | sub
  deriving DecidableEq

def AddSub.clif : AddSub → Clif.BinaryOp
  | .add => .iadd | .sub => .isub

def AddSub.math (op : AddSub) {w : Nat} (x y : BitVec w) : BitVec w :=
  match op with | .add => x + y | .sub => x - y

def AddSub.operand (op : AddSub) (y : BitVec 64) : BitVec 64 :=
  match op with | .add => y | .sub => ~~~y

def AddSub.initial : AddSub → BitVec 1
  | .add => 0 | .sub => 1

def AddSub.awc (op : AddSub) (x y : BitVec 64) (c : BitVec 1) :=
  Arm.AddWithCarry x (op.operand y) c

def AddSub.low (op : AddSub) (x y : BitVec 64) := op.awc x y op.initial

theorem AddSub.low_result (op : AddSub) (x y : BitVec 64) :
    (op.low x y).1 = op.math x y := by
  cases op
  · exact Arm.fst_AddWithCarry_eq_add x y
  · change (Arm.AddWithCarry x (~~~y) 1#1).1 = x - y
    rw [Arm.fst_AddWithCarry_eq_sub_neg, BitVec.not_not]

private theorem awc_sum (x y : BitVec 64) (c : BitVec 1) :
    ((x.setWidth 65) + (y.setWidth 65) + (c.setWidth 65)).toNat = x.toNat + y.toNat + c.toNat := by
  have a := x.isLt
  have b := y.isLt
  have d := c.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, Nat.reducePow]
  omega

private theorem awc_c (x y : BitVec 64) (c : BitVec 1) :
    (Arm.AddWithCarry x y c).2.c = if 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat then 1 else 0 := by
  let sum : BitVec 65 := x.setWidth 65 + y.setWidth 65 + c.setWidth 65
  have nt : sum.toNat = x.toNat + y.toNat + c.toNat := awc_sum x y c
  change (if (sum.setWidth 64).setWidth 65 = sum then (0#1) else 1) = _
  have eq : ((sum.setWidth 64).setWidth 65 = sum) ↔ sum.toNat < 2 ^ 64 := by
    constructor
    · intro h
      have ht := congrArg BitVec.toNat h
      simp only [BitVec.toNat_setWidth, Nat.reducePow] at ht ⊢
      omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt sum.isLt]
  by_cases h : sum.toNat < 2 ^ 64
  · simp [eq.mpr h, show ¬ (2 ^ 64 ≤ x.toNat + y.toNat + c.toNat) by omega]
  · simp [show (sum.setWidth 64).setWidth 65 ≠ sum from fun k => h (eq.mp k),
      show 2 ^ 64 ≤ x.toNat + y.toNat + c.toNat by omega]

private theorem add_c (x y : BitVec 64) :
    (AddSub.add.low x y).2.c = if (x + y).ult x then 1 else 0 := by
  change (Arm.AddWithCarry x y 0#1).2.c = _
  have a := x.isLt
  have b := y.isLt
  rw [awc_c]
  simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_zero, Nat.add_zero,
    BitVec.toNat_add, Nat.reducePow]
  congr 1
  apply propext
  omega

private theorem sub_c (x y : BitVec 64) :
    (AddSub.sub.low x y).2.c = if x.ult (x - y) then 0 else 1 := by
  change (Arm.AddWithCarry x (~~~y) 1#1).2.c = _
  have a := x.isLt
  have b := y.isLt
  rw [awc_c]
  simp only [BitVec.ult_eq_decide, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_not,
    BitVec.toNat_sub, Nat.reducePow, Nat.reduceMod]
  have h : 18446744073709551616 ≤ x.toNat + (18446744073709551615 - y.toNat) + 1 ↔
      ¬ x.toNat < (18446744073709551616 - y.toNat + x.toNat) % 18446744073709551616 := by omega
  by_cases k : x.toNat < (18446744073709551616 - y.toNat + x.toNat) % 18446744073709551616
  · simp [k, show ¬ 18446744073709551616 ≤ x.toNat + (18446744073709551616 - 1 - y.toNat) + 1
      from fun p => h.mp p k]
  · simp [k, show 18446744073709551616 ≤ x.toNat + (18446744073709551616 - 1 - y.toNat) + 1
      from h.mpr k]

private theorem add_one (x y : BitVec 64) :
    (Arm.AddWithCarry x y 1#1).1 = x + y + 1 := by
  rw [Arm.fst_AddWithCarry_eq_sub_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, Nat.reducePow,
    show (1 : BitVec 64).toNat = 1 by decide]
  have := y.isLt
  omega

private theorem sub_borrow (x y : BitVec 64) :
    (Arm.AddWithCarry x (~~~y) 0#1).1 = x - y - 1 := by
  rw [Arm.fst_AddWithCarry_eq_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_not, Nat.reducePow,
    show (1 : BitVec 64).toNat = 1 by decide]
  have := y.isLt
  omega

private theorem join_halves {z : BitVec 128} {hi lo : BitVec 64}
    (high : hi = z.extractLsb' 64 64) (low : lo = z.extractLsb' 0 64) : hi ++ lo = z := by
  subst hi lo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- ADDS/ADC and SUBS/SBC reproduce the wrapped CLIF pair for every argument. Arm's
subtraction C flag represents *no borrow*, and only the low operation supplies it. -/
theorem addSub_pair (op : AddSub) (xl xh yl yh : BitVec 64) :
    (op.awc xh yh (op.low xl yl).2.c).1 ++ (op.low xl yl).1 =
      op.math (xh ++ xl) (yh ++ yl) := by
  rw [op.low_result]
  apply join_halves
  · cases op
    · change (Arm.AddWithCarry xh yh (AddSub.add.low xl yl).2.c).1 = _
      rw [add_c]
      change _ = (xh ++ xl + (yh ++ yl)).extractLsb' 64 64
      rw [Opt.Legal.add128_hi]
      cases h : (xl + yl).ult xl
      · simpa [h] using Arm.fst_AddWithCarry_eq_add xh yh
      · simpa [h] using add_one xh yh
    · change (Arm.AddWithCarry xh (~~~yh) (AddSub.sub.low xl yl).2.c).1 = _
      rw [sub_c]
      change _ = (xh ++ xl - (yh ++ yl)).extractLsb' 64 64
      rw [Opt.Legal.sub128_hi]
      cases h : xl.ult (xl - yl)
      · simpa [h] using Arm.fst_AddWithCarry_eq_sub_neg xh (~~~yh)
      · simpa [h] using sub_borrow xh yh
  · cases op <;> apply BitVec.eq_of_toNat_eq <;>
      simp only [AddSub.math, Opt.Legal.toNat_lo, Opt.Legal.append_toNat, BitVec.toNat_add,
        BitVec.toNat_sub, Nat.reducePow] <;> omega

/-- The high word of a sign-extended i64 is the 63-bit arithmetic shift. -/
theorem signed_pair (x : BitVec 64) : x.sshiftRight 63 ++ x = x.signExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and]
  by_cases h : i < 64
  · simp [h]
  · rw [ite_eq_right h, ite_eq_right h, BitVec.getLsbD_sshiftRight]
    have z : 63 + (i - 64) < 64 ↔ i = 64 := by omega
    simp only [show ¬ 64 ≤ i - 64 by omega, decide_false, Bool.not_false, Bool.true_and, z]
    split
    · rename_i h'; subst i; exact (BitVec.msb_eq_getLsbD_last x).symm
    · rfl

theorem unsigned_pair (x : BitVec 64) : 0#64 ++ x = x.setWidth 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  split
  · rfl
  · rename_i h
    simpa only [BitVec.getLsbD_zero] using (BitVec.getLsbD_of_ge x i (by omega)).symm

def extWord (signed : Bool) (x : BitVec 64) : BitVec 128 :=
  if signed then x.signExtend 128 else x.setWidth 128

def mulHi (signed : Bool) (x y : BitVec 64) : BitVec 64 :=
  (extWord signed x * extWord signed y).extractLsb' 64 64

private theorem low_word (x : BitVec 128) : x.extractLsb' 0 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, Nat.zero_add]

private theorem extWord_lo (signed : Bool) (x : BitVec 64) :
    (extWord signed x).setWidth 64 = x := by
  rw [← low_word]
  cases signed
  · change (x.setWidth 128).extractLsb' 0 64 = x
    rw [← unsigned_pair, Opt.Legal.lo_app]
  · change (x.signExtend 128).extractLsb' 0 64 = x
    rw [← signed_pair, Opt.Legal.lo_app]

theorem ext_mul_pair (signed : Bool) (x y : BitVec 64) :
    mulHi signed x y ++ (x * y) = extWord signed x * extWord signed y := by
  apply join_halves rfl
  rw [low_word, BitVec.setWidth_mul _ _ (by decide), extWord_lo, extWord_lo]

theorem full_mul_pair (xl xh yl yh : BitVec 64) :
    (xh * yl + (xl * yh + mulHi false xl yl)) ++ (xl * yl) = (xh ++ xl) * (yh ++ yl) := by
  rw [Opt.Legal.mul128]
  change (xh * yl + (xl * yh + Clif.Sem.umulhi xl yl)) ++ (xl * yl) =
    (xl * yh + xh * yl + Clif.Sem.umulhi xl yl) ++ (xl * yl)
  rw [← BitVec.add_assoc, BitVec.add_comm (xh * yl) (xl * yh)]

end E2E.I128Arith
