import FV.Backend.Proof.RefinesInsts2
import FV.Backend.Proof.StockPopcountMath

namespace E2E.I128WideUnary

open Backend.Proof

private theorem byte_lo (hi lo : BitVec 64) (off : Nat) (bound : off + 8 ≤ 64) :
    (hi ++ lo).extractLsb' off 8 = lo.extractLsb' off 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi', decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, ite_eq_left (show off + i < 64 by omega)]

private theorem byte_hi (hi lo : BitVec 64) (off : Nat) (bound : 64 ≤ off) :
    (hi ++ lo).extractLsb' off 8 = hi.extractLsb' (off - 64) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi', decide_true, Bool.true_and]
  rw [BitVec.getLsbD_append, ite_eq_right (show ¬ off + i < 64 by omega),
    show off + i - 64 = off - 64 + i by omega]

set_option maxRecDepth 8000 in
private theorem cnt_pair (hi lo : BitVec 64) :
    Arm.DPSFP.cnt_aux 0 16 (hi ++ lo) 0#128 = cntBytes hi ++ cntBytes lo := by
  iterate 16 rw [Arm.DPSFP.cnt_aux, ite_eq_right (by decide)]
  rw [Arm.DPSFP.cnt_aux, ite_eq_left (by decide)]
  simp only [Arm.elem_set, Arm.elem_get, Arm.BitVec.partInstall, cntBytes, byteOf, Nat.reduceMul, Nat.reduceAdd]
  simp (disch := decide) only [byte_lo, byte_hi, Nat.reduceSub]
  generalize (lo.extractLsb' 0 8).cpop = l0
  generalize (lo.extractLsb' 8 8).cpop = l1
  generalize (lo.extractLsb' 16 8).cpop = l2
  generalize (lo.extractLsb' 24 8).cpop = l3
  generalize (lo.extractLsb' 32 8).cpop = l4
  generalize (lo.extractLsb' 40 8).cpop = l5
  generalize (lo.extractLsb' 48 8).cpop = l6
  generalize (lo.extractLsb' 56 8).cpop = l7
  generalize (hi.extractLsb' 0 8).cpop = h0
  generalize (hi.extractLsb' 8 8).cpop = h1
  generalize (hi.extractLsb' 16 8).cpop = h2
  generalize (hi.extractLsb' 24 8).cpop = h3
  generalize (hi.extractLsb' 32 8).cpop = h4
  generalize (hi.extractLsb' 40 8).cpop = h5
  generalize (hi.extractLsb' 48 8).cpop = h6
  generalize (hi.extractLsb' 56 8).cpop = h7
  bv_bits

private theorem addv_pair (hi lo : BitVec 64) :
    Arm.DPSFP.addv_aux 0 16 8 (hi ++ lo) 0#8 = (addvBytes lo).setWidth 8 + (addvBytes hi).setWidth 8 := by
  iterate 16 rw [Arm.DPSFP.addv_aux, ite_eq_right (by decide)]
  rw [Arm.DPSFP.addv_aux, ite_eq_left (by decide)]
  simp (disch := decide) only [addvBytes, byteOf, Arm.elem_get, Nat.reduceMul, Nat.reduceAdd,
    BitVec.zero_add, BitVec.add_assoc, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
  simp (disch := decide) only [byte_lo, byte_hi, Nat.reduceSub]

def nativePopcount (x : BitVec 128) : BitVec 8 :=
  Arm.DPSFP.addv_aux 0 16 8 (Arm.DPSFP.cnt_aux 0 16 x 0#128) 0#8

theorem nativePopcount_eq (hi lo : BitVec 64) :
    0#64 ++ (nativePopcount (hi ++ lo)).setWidth 64 = Clif.Sem.popcnt (hi ++ lo) := by
  rw [nativePopcount, cnt_pair, addv_pair,
    Backend.Stock.Proof.ScalarPopcount.stock_popcount_sum_full,
    Backend.Stock.Proof.ScalarPopcount.stock_popcount_sum_full]
  apply BitVec.eq_of_toNat_eq
  have hh := BitVec.toNat_cpop_le hi
  have hl := BitVec.toNat_cpop_le lo
  simp only [Clif.Sem.popcnt, BitVec.toNat_append, BitVec.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or,
    BitVec.toNat_cpop_append, BitVec.toNat_setWidth, BitVec.toNat_add, Nat.reducePow]
  omega

end E2E.I128WideUnary
