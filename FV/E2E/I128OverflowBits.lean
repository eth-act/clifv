import FV.E2E.I128ArithBits

namespace E2E.I128Arith

inductive OverflowCond where
  | carry | borrow | signed
  deriving DecidableEq

def OverflowCond.test : OverflowCond → Arm.PState → Bool
  | .carry, f => f.c == 1#1
  | .borrow, f => f.c == 0#1
  | .signed, f => f.v == 1#1

structure Overflow where
  op : AddSub
  signed : Bool

def Overflow.condition (o : Overflow) : OverflowCond :=
  if o.signed then .signed else match o.op with | .add => .carry | .sub => .borrow

def Overflow.clif : Overflow → Clif.OverflowOp
  | ⟨.add, false⟩ => .uaddOverflow
  | ⟨.add, true⟩ => .saddOverflow
  | ⟨.sub, false⟩ => .usubOverflow
  | ⟨.sub, true⟩ => .ssubOverflow

theorem Overflow.result (o : Overflow) (x y : BitVec 128) :
    (Clif.Sem.overflow o.clif x y).1 = o.op.math x y := by
  rcases o with ⟨op, signed⟩
  cases op <;> cases signed <;> rfl

private theorem c_bounds (x y : BitVec 64) :
    ((AddSub.add.low x y).2.c.toNat = if 2^64 ≤ x.toNat + y.toNat then 1 else 0) ∧
    ((AddSub.sub.low x y).2.c.toNat = if y.toNat ≤ x.toNat then 1 else 0) := by
  have := y.isLt
  constructor
  · change (Arm.AddWithCarry x y 0#1).2.c.toNat = _
    rw [awc_c]
    simp only [BitVec.toNat_zero, Nat.add_zero]
    split <;> rfl
  · change (Arm.AddWithCarry x (~~~y) 1#1).2.c.toNat = _
    rw [awc_c, BitVec.toNat_not]
    have e : 2^64 ≤ x.toNat + (2^64 - 1 - y.toNat) + (1#1).toNat ↔ y.toNat ≤ x.toNat := by
      change 2^64 ≤ x.toNat + (2^64 - 1 - y.toNat) + 1 ↔ _
      omega
    simp only [e]
    split <;> rfl

private theorem signed_sum (x y : BitVec 64) (c : BitVec 1) :
    (x.signExtend 65 + y.signExtend 65 + c.setWidth 65).toInt =
      x.toInt + y.toInt + (c.toNat : Int) := by
  have a := x.le_toInt; have b := BitVec.toInt_lt (x := x)
  have d := y.le_toInt; have e := BitVec.toInt_lt (x := y)
  have k := c.isLt
  have hc : (c.setWidth 65).toInt = (c.toNat : Int) := by
    rw [BitVec.toInt_setWidth, Int.bmod_eq_of_le] <;> omega
  simp only [BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65), hc]
  rw [Int.bmod_eq_of_le (n := x.toInt + y.toInt) (by omega) (by omega)]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem same_slice (x y : BitVec 64) (c : BitVec 1) :
    (x.signExtend 65 + y.signExtend 65 + c.setWidth 65).setWidth 64 =
      (x.setWidth 65 + y.setWidth 65 + c.setWidth 65).setWidth 64 := by
  have hx (z : BitVec 64) : (z.signExtend 65).setWidth 64 = z := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
      show i < 65 by omega, ite_true]
  simp only [BitVec.setWidth_add _ _ (by decide : 64 ≤ 65), hx,
    BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_eq]

private theorem v_bounds (x y : BitVec 64) (c : BitVec 1) :
    ((Arm.AddWithCarry x y c).2.v == 1#1) =
      (decide (2^63 ≤ x.toInt + y.toInt + (c.toNat : Int)) ||
        decide (x.toInt + y.toInt + (c.toNat : Int) < -2^63)) := by
  let ss : BitVec 65 := x.signExtend 65 + y.signExtend 65 + c.setWidth 65
  let us : BitVec 65 := x.setWidth 65 + y.setWidth 65 + c.setWidth 65
  change ((if (us.setWidth 64).signExtend 65 = ss then 0#1 else 1#1) == 1#1) = _
  have eq : (us.setWidth 64).signExtend 65 = ss ↔ -2^63 ≤ ss.toInt ∧ ss.toInt < 2^63 := by
    rw [← same_slice x y c, ← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by decide : 64 ≤ 65)]
    constructor
    · intro e
      rw [← e]
      exact ⟨(ss.setWidth 64).le_toInt, BitVec.toInt_lt⟩
    · rintro ⟨lo, hi⟩
      change (ss.setWidth 64).toInt = ss.toInt
      rw [← BitVec.signExtend_eq_setWidth_of_le ss (by decide : 64 ≤ 65)]
      rw [BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide : 64 ≤ 65)]
      exact Int.bmod_eq_of_le (by omega) (by omega)
  simp only [eq, show ss.toInt = _ from signed_sum x y c]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split <;> simp <;> omega

private theorem not_signed (x : BitVec 64) : (~~~x).toInt = -x.toInt - 1 := by
  have := x.isLt
  rw [BitVec.toInt_eq_toNat_cond (~~~x), BitVec.toInt_eq_toNat_cond x, BitVec.toNat_not]
  split <;> split <;> omega

/-- The high limb's architectural C/V is exactly CLIF's overflow flag: C is carry
on addition and *no borrow* on subtraction; V is signed overflow in either case. -/
theorem Overflow.flag (o : Overflow) (xl xh yl yh : BitVec 64) :
    o.condition.test (o.op.awc xh yh (o.op.low xl yl).2.c).2 =
      (Clif.Sem.overflow o.clif (xh ++ xl) (yh ++ yl)).2 := by
  rcases o with ⟨op, signed⟩
  have ha := xl.isLt; have hb := yl.isLt; have hc := xh.isLt; have hd := yh.isLt
  cases op <;> cases signed
  · change ((Arm.AddWithCarry xh yh (AddSub.add.low xl yl).2.c).2.c == 1#1) =
      (xh ++ xl).uaddOverflow (yh ++ yl)
    rw [awc_c, (c_bounds xl yl).1]
    simp only [BitVec.uaddOverflow, Opt.Legal.append_toNat, Nat.reducePow]
    split <;> split <;> simp_all <;> omega
  · change ((Arm.AddWithCarry xh yh (AddSub.add.low xl yl).2.c).2.v == 1#1) =
      (xh ++ xl).saddOverflow (yh ++ yl)
    rw [v_bounds, (c_bounds xl yl).1]
    simp only [BitVec.saddOverflow, BitVec.toInt_append]
    split <;> rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, decide_eq_true_eq,
      show (64 == (0 : Nat)) = false by decide, Bool.false_eq_true, ite_false] <;> omega
  · change ((Arm.AddWithCarry xh (~~~yh) (AddSub.sub.low xl yl).2.c).2.c == 0#1) =
      (xh ++ xl).usubOverflow (yh ++ yl)
    rw [awc_c, (c_bounds xl yl).2, BitVec.toNat_not]
    have hnot : (2^64 - 1 - yh.toNat : Nat) + yh.toNat = 2^64 - 1 := by omega
    generalize hx : 2^64 - 1 - yh.toNat = ynot at *
    simp only [BitVec.usubOverflow_eq, BitVec.lt_def, Opt.Legal.append_toNat, Nat.reducePow]
    split <;> split <;> simp_all <;> simp only [BitVec.le_def, BitVec.lt_def] at * <;> omega
  · change ((Arm.AddWithCarry xh (~~~yh) (AddSub.sub.low xl yl).2.c).2.v == 1#1) =
      (xh ++ xl).ssubOverflow (yh ++ yl)
    rw [v_bounds, not_signed, (c_bounds xl yl).2]
    simp only [BitVec.ssubOverflow, BitVec.toInt_append]
    split <;> rw [Bool.eq_iff_iff] <;> simp only [Bool.or_eq_true, decide_eq_true_eq,
      show (64 == (0 : Nat)) = false by decide, Bool.false_eq_true, ite_false] <;> omega

end E2E.I128Arith
