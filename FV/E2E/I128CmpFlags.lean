import FV.Backend.Proof.IselSemCmp

/-! The two-word subtraction uses C from the low half and N xor V from the high half.
The high-half subtraction includes the borrow; comparing the high halves alone is wrong when
both highs agree, and comparing a decremented signed high can overflow. -/

namespace E2E.I128Cmp
open Backend Backend.Proof

def borrowFlags (x y : BitVec 64) (c : BitVec 1) : Arm.PState := (Arm.AddWithCarry x (~~~y) c).2

theorem borrow_c (x y : BitVec 64) (c : BitVec 1) : (borrowFlags x y c).c =
    if y.toNat + 1 ≤ x.toNat + c.toNat then 1#1 else 0#1 := by
  simp only [borrowFlags, Arm.AddWithCarry, Arm.make_pstate]
  split <;> split <;> bv_omega

private theorem not_int (y : BitVec 64) : (~~~y).toInt = -y.toInt - 1 := by
  rw [BitVec.toInt_not]
  simp only [BitVec.toInt_eq_toNat_cond, Int.bmod_def]
  have := y.isLt
  split <;> split <;> omega

private def diff (x y : BitVec 64) (c : BitVec 1) : Int := x.toInt - y.toInt + c.toNat - 1

private theorem diff_bounds (x y : BitVec 64) (c : BitVec 1) :
    -(2^64 : Int) ≤ diff x y c ∧ diff x y c < (2^64 : Int) := by
  have hx := x.toInt_lt; have hy := y.toInt_lt
  have hx' := x.le_toInt; have hy' := y.le_toInt
  have hc := c.isLt
  simp only [Nat.reduceSub, Nat.reducePow] at hx hy hx' hy' hc
  unfold diff
  omega

private theorem wide_diff (x y : BitVec 64) (c : BitVec 1) :
    (x.signExtend 65 + (~~~y).signExtend 65 + c.zeroExtend 65).toInt = diff x y c := by
  have hx := x.toInt_lt; have hy := y.toInt_lt
  have hx' := x.le_toInt; have hy' := y.le_toInt
  have hc := c.isLt
  simp only [Nat.reduceSub, Nat.reducePow] at hx hy hx' hy' hc
  rw [BitVec.toInt_add, BitVec.toInt_add, BitVec.toInt_signExtend_of_le (by decide),
    BitVec.toInt_signExtend_of_le (by decide), not_int, BitVec.zeroExtend_eq_setWidth, BitVec.toInt_setWidth]
  simp only [Int.bmod_def, Nat.reducePow] at *
  unfold diff
  repeat' split
  all_goals omega

private theorem word_diff (x y : BitVec 64) (c : BitVec 1) :
    (Arm.AddWithCarry x (~~~y) c).1 =
    (x.signExtend 65 + (~~~y).signExtend 65 + c.zeroExtend 65).setWidth 64 := by
  simp only [Arm.AddWithCarry, BitVec.zeroExtend_eq_setWidth]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_signExtend, Nat.reducePow]
  have hx := x.isLt
  have hy := (~~~y).isLt
  have hc := c.isLt
  simp only [Nat.reducePow] at hx hy hc
  repeat' split
  all_goals omega

private theorem msb_int (r : BitVec 64) : Arm.BitVec.lsb r 63 = 1#1 ↔ r.toInt < 0 := by
  have := r.isLt
  simp only [Arm.BitVec.lsb, BitVec.toNat_eq, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
  split <;> omega

private theorem bit_cases (c : BitVec 1) : c = 0#1 ∨ c = 1#1 := by
  have h := c.isLt
  have h' : c.toNat = 0 ∨ c.toNat = 1 := by omega
  rcases h' with e | e
  · exact .inl (BitVec.eq_of_toNat_eq e)
  · exact .inr (BitVec.eq_of_toNat_eq e)

/-- The signed condition after subtract-with-borrow, including high-half overflow. -/
theorem borrow_nv (x y : BitVec 64) (c : BitVec 1) :
    ((borrowFlags x y c).n = (borrowFlags x y c).v) ↔ 0 ≤ diff x y c := by
  let d := x.signExtend 65 + (~~~y).signExtend 65 + c.zeroExtend 65
  let r := d.setWidth 64
  have hd : d.toInt = diff x y c := wide_diff x y c
  have hr : r.toInt = (diff x y c).bmod (2^64 : Nat) := by
    change (d.setWidth 64).toInt = _
    rw [BitVec.toInt_setWidth]
    have h := d.isLt
    simp only [BitVec.toInt_eq_toNat_cond, Int.bmod_def] at hd ⊢
    split at hd <;> split <;> split <;> omega
  have hv : r.signExtend 65 = d ↔ r.toInt = diff x y c := by
    rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by decide), hd]
  have hn := msb_int r
  have hn0 : Arm.BitVec.lsb r 63 = 0#1 ↔ 0 ≤ r.toInt := by
    rcases bit_cases (Arm.BitVec.lsb r 63) with h | h <;> simp_all <;> omega
  have hBounds := diff_bounds x y c
  have heq : (Arm.AddWithCarry x (~~~y) c).1 = r := word_diff x y c
  change Arm.BitVec.lsb (Arm.AddWithCarry x (~~~y) c).1 63 =
    (if (Arm.AddWithCarry x (~~~y) c).1.signExtend 65 = d then 0#1 else 1#1) ↔ _
  rw [heq]
  by_cases he : r.toInt = diff x y c
  · rw [ite_eq_left (hv.mpr he), hn0, he]
  · rw [ite_eq_right (fun h => he (hv.mp h)), hn]
    rw [Int.bmod_def] at hr
    split at hr <;> omega

private theorem append_nat (hi lo : BitVec 64) : (hi ++ lo).toNat = hi.toNat * 2^64 + lo.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt lo.isLt]

private theorem append_int (hi lo : BitVec 64) : (hi ++ lo).toInt = hi.toInt * 2^64 + lo.toNat := by
  have h := append_nat hi lo
  have h' := lo.isLt
  simp only [BitVec.toInt_eq_toNat_cond, h, Nat.reducePow]
  split <;> split <;> simp only [Int.natCast_add, Int.natCast_mul, Int.reduceMul] <;> omega

/-- The high compare does not need the high Z flag for orderings. Strict greater-than and
less-or-equal are implemented using the opposite subtraction order. -/
theorem high_conditions (xl xh yl yh : BitVec 64) :
    let ps := borrowFlags xh yh (cmpFlags xl yl).c
    (condOn Cond.lt.bits ps = Clif.Sem.intcc .slt (xh ++ xl) (yh ++ yl)) ∧
    (condOn Cond.ge.bits ps = Clif.Sem.intcc .sge (xh ++ xl) (yh ++ yl)) ∧
    (condOn Cond.lo.bits ps = Clif.Sem.intcc .ult (xh ++ xl) (yh ++ yl)) ∧
    (condOn Cond.hs.bits ps = Clif.Sem.intcc .uge (xh ++ xl) (yh ++ yl)) := by
  have hc : (cmpFlags xl yl).c = if yl.toNat ≤ xl.toNat then 1#1 else 0#1 := by
    change (borrowFlags xl yl 1#1).c = _
    rw [borrow_c]
    simp
  have hn := borrow_nv xh yh (cmpFlags xl yl).c
  have hu := borrow_c xh yh (cmpFlags xl yl).c
  have hi₁ := append_int xh xl; have hi₂ := append_int yh yl
  have hn₁ := append_nat xh xl; have hn₂ := append_nat yh yl
  have hl := xl.isLt; have hr := yl.isLt
  change (_ = _) ∧ (_ = _) ∧ (_ = _) ∧ (_ = _)
  have hs : 0 ≤ diff xh yh (cmpFlags xl yl).c ↔ (yh ++ yl).toInt ≤ (xh ++ xl).toInt := by
    rw [hi₁, hi₂, diff, hc]
    split <;> simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod] <;> omega
  have hh : yh.toNat + 1 ≤ xh.toNat + (cmpFlags xl yl).c.toNat ↔ (yh ++ yl).toNat ≤ (xh ++ xl).toNat := by
    rw [hn₁, hn₂, hc]
    split <;> simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.zero_mod] <;> omega
  have hC : (borrowFlags xh yh (cmpFlags xl yl).c).c = 1#1 ↔ (yh ++ yl).toNat ≤ (xh ++ xl).toNat := by
    rw [hu]
    split <;> simp_all only [← hh, reduceCtorEq, iff_true, iff_false, BitVec.reduceEq]
  simp only [Clif.Sem.intcc, BitVec.slt, BitVec.sle, BitVec.ult, BitVec.ule]
  rw [show (condOn Cond.lt.bits (borrowFlags xh yh (cmpFlags xl yl).c)) =
      !(decide ((borrowFlags xh yh (cmpFlags xl yl).c).n = (borrowFlags xh yh (cmpFlags xl yl).c).v)) from rfl]
  rw [show (condOn Cond.ge.bits (borrowFlags xh yh (cmpFlags xl yl).c)) =
      decide ((borrowFlags xh yh (cmpFlags xl yl).c).n = (borrowFlags xh yh (cmpFlags xl yl).c).v) from rfl]
  rw [show (condOn Cond.lo.bits (borrowFlags xh yh (cmpFlags xl yl).c)) =
      !(decide ((borrowFlags xh yh (cmpFlags xl yl).c).c = 1#1)) from rfl]
  rw [show (condOn Cond.hs.bits (borrowFlags xh yh (cmpFlags xl yl).c)) =
      decide ((borrowFlags xh yh (cmpFlags xl yl).c).c = 1#1) from rfl]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, hn, hs, hC,
      BitVec.lt_def, BitVec.le_def] <;> omega

/-- The stock CCMP chain uses a zero NZCV fallback, clearing Z when the low halves differ. -/
def eqFlags (xl xh yl yh : BitVec 64) : Arm.PState :=
  if condOn Cond.eq.bits (cmpFlags xl yl) then cmpFlags xh yh else Arm.make_pstate 0 0 0 0

private theorem pair_eq (xh xl yh yl : BitVec 64) : (xh ++ xl = yh ++ yl) ↔ xh = yh ∧ xl = yl := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using
              congrArg (fun a : BitVec 128 => a.extractLsb' 64 64) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using
        congrArg (fun a : BitVec 128 => a.extractLsb' 0 64) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem eq_conditions (xl xh yl yh : BitVec 64) :
    (condOn Cond.eq.bits (eqFlags xl xh yl yh) = Clif.Sem.intcc .eq (xh ++ xl) (yh ++ yl)) ∧
    (condOn Cond.ne.bits (eqFlags xl xh yl yh) = Clif.Sem.intcc .ne (xh ++ xl) (yh ++ yl)) := by
  have h₁ : condOn Cond.eq.bits (cmpFlags xl yl) = (xl == yl) := condOn_cmp_64 .eq xl yl
  have h₂ : condOn Cond.eq.bits (cmpFlags xh yh) = (xh == yh) := condOn_cmp_64 .eq xh yh
  have h₃ : condOn Cond.ne.bits (cmpFlags xh yh) = (xh != yh) := condOn_cmp_64 .ne xh yh
  unfold eqFlags
  rw [h₁]
  by_cases h : xl = yl
  · subst yl
    have hPair : (xh ++ xl == yh ++ xl) = (xh == yh) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq, pair_eq, and_true]
    simp only [BEq.rfl, ite_true, h₂, h₃, Clif.Sem.intcc, bne, hPair, and_self]
  · have hn : xh ++ xl ≠ yh ++ yl := fun e => h (pair_eq .. |>.mp e).2
    have hf : (xl == yl) = false := by simpa using h
    have hw : (xh ++ xl == yh ++ yl) = false := by simpa using hn
    rw [hf]
    simp only [Bool.false_eq_true, ite_false, Clif.Sem.intcc, hw, bne]
    decide

def eqChain (cc : Clif.IntCC) : Bool := cc == .eq || cc == .ne

def swapped : Clif.IntCC → Bool
  | .sle | .ule | .sgt | .ugt => true
  | _ => false

def cond : Clif.IntCC → Cond
  | .eq => .eq | .ne => .ne
  | .slt | .sgt => .lt | .ult | .ugt => .lo
  | .sge | .sle => .ge | .uge | .ule => .hs

def finalFlags (eq : Bool) (xl xh yl yh : BitVec 64) : Arm.PState :=
  if eq then eqFlags xl xh yl yh else borrowFlags xh yh (cmpFlags xl yl).c

theorem condition (cc : Clif.IntCC) (xl xh yl yh : BitVec 64) :
    let ps := if swapped cc then finalFlags (eqChain cc) yl yh xl xh else finalFlags (eqChain cc) xl xh yl yh
    condOn (cond cc).bits ps = Clif.Sem.intcc cc (xh ++ xl) (yh ++ yl) := by
  have e := eq_conditions xl xh yl yh
  have a := high_conditions xl xh yl yh
  have b := high_conditions yl yh xl xh
  cases cc with
  | eq => exact e.1
  | ne => exact e.2
  | slt => exact a.1
  | sge => exact a.2.1
  | sgt => exact b.1
  | sle => exact b.2.1
  | ult => exact a.2.2.1
  | uge => exact a.2.2.2
  | ugt => exact b.2.2.1
  | ule => exact b.2.2.2

end E2E.I128Cmp
