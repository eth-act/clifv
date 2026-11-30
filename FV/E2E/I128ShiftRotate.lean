import FV.E2E.I128ShiftMachine
import FV.E2E.I128ShiftSource

namespace E2E.I128Shift

/-- The stock cross-word shift, expressed in terms of the incoming register expressions. -/
def wideOut (op : Op) (lo hi a : Expr) : Outputs :=
  let inv := Expr.compl a
  match op with
  | .left =>
    let l := Expr.shift .left true lo a
    let h := Expr.bor true (.shift .left true hi a) (.shift .right true (.fixed .shr1 lo) inv)
    ⟨.select a l h, .select a .zero l⟩
  | .right | .signed =>
    let l := Expr.bor true (.shift .right true lo a) (.shift .left true (.fixed .shl1 hi) inv)
    let h := Expr.shift op true hi a
    ⟨.select a (if op = .signed then .fixed .sign hi else .zero) h, .select a h l⟩

theorem wideOut_eval (op : Op) (s : Arm.ArmState) (lo hi a : Expr) :
    ((wideOut op lo hi a).hi.eval s ++ (wideOut op lo hi a).lo.eval s) =
      op.eval (hi.eval s ++ lo.eval s) (a.eval s) := by
  rw [← widePair_eq]
  cases op <;> simp [wideOut, Expr.eval, shiftWord, Sz, complWord, orWord, Fixed.eval, widePair] <;> rfl

/-- A wide rotate combines opposite 128-bit shifts at complementary effective amounts. -/
def wideRotateOut (left : Bool) (lo hi a : Expr) : Outputs :=
  let (o₁, o₂) := if left then (Op.left, Op.right) else (Op.right, Op.left)
  let first := wideOut o₁ lo hi a
  let second := wideOut o₂ lo hi (.sub true .c128 a)
  ⟨.bor true first.hi second.hi, .bor true first.lo second.lo⟩

private theorem mod_complement128 (a : BitVec 64) :
    (128#64 - a).toNat % 128 = (128 - a.toNat % 128) % 128 := by
  rw [BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  have := a.isLt
  omega

private theorem wide_rotate_words (left : Bool) (x : BitVec 128) (a : BitVec 64) :
    let (o₁, o₂) := if left then (Op.left, Op.right) else (Op.right, Op.left)
    o₁.eval x a ||| o₂.eval x (128#64 - a) = (SourceOp.rotate left).eval x a := by
  have hn : a.toNat % 128 < 128 := Nat.mod_lt _ (by decide)
  have h := mod_complement128 a
  cases left <;> simp only [Op.eval, Op.shift, SourceOp.eval, SourceOp.apply, h,
    reduceCtorEq, ite_true, ite_false]
  all_goals
    by_cases hz : a.toNat % 128 = 0
    · rw [hz]
      simp [BitVec.rotateLeft_def, BitVec.rotateRight_def, BitVec.shiftLeft_eq_zero,
        BitVec.ushiftRight_eq_zero]
    · have hk : 128 - a.toNat % 128 < 128 := by omega
      simp [BitVec.rotateLeft_def, BitVec.rotateRight_def, Nat.mod_eq_of_lt hk]

theorem wideRotateOut_eval (left : Bool) (s : Arm.ArmState) (lo hi a : Expr) :
    ((wideRotateOut left lo hi a).hi.eval s ++ (wideRotateOut left lo hi a).lo.eval s) =
      (SourceOp.rotate left).eval (hi.eval s ++ lo.eval s) (a.eval s) := by
  let b := Expr.sub true .c128 a
  have eq : b.eval s = 128#64 - a.eval s := by
    simp [b, Expr.eval, subWord, Sz] <;> rfl
  have pair (o : Op) (p : Expr) := wideOut_eval o s lo hi p
  have combine (first second : Outputs) :
      (Expr.bor true first.hi second.hi).eval s ++ (Expr.bor true first.lo second.lo).eval s =
        (first.hi.eval s ++ first.lo.eval s) ||| (second.hi.eval s ++ second.lo.eval s) := by
    rw [BitVec.or_append]
    simp [Expr.eval, orWord, Sz] <;> rfl
  have proof (p q : Op) :
      (Expr.bor true (wideOut p lo hi a).hi (wideOut q lo hi b).hi).eval s ++
        (Expr.bor true (wideOut p lo hi a).lo (wideOut q lo hi b).lo).eval s =
      p.eval (hi.eval s ++ lo.eval s) (a.eval s) |||
        q.eval (hi.eval s ++ lo.eval s) (128#64 - a.eval s) := by
    rw [combine, pair, pair, eq]
  cases left
  · exact (proof .right .left).trans (wide_rotate_words false _ _)
  · exact (proof .left .right).trans (wide_rotate_words true _ _)

private def Mask.ext : Mask → Ext
  | .low3 => .u8 | .low4 => .u16

private def smallRotateOut (m : Mask) (left : Bool) (a : Expr) : Expr :=
  let amount := if left then Expr.sub false .zero a else a
  let v := Expr.extend m.ext (.input 0)
  let amt := Expr.mask m amount
  let comp := Expr.sub false .zero (.subWidth m amt)
  .bor false (.shift .left false v comp) (.shift .right false v amt)

def narrowRotateOut (w : Width) (left : Bool) (a : Expr) : Expr :=
  match w with
  | .b8 => smallRotateOut .low3 left a
  | .b16 => smallRotateOut .low4 left a
  | .b32 | .b64 =>
    let wide := decide (w = .b64)
    .ror wide (.input 0) (if left then .sub wide .zero a else a)

private theorem neg_mod (wide : Bool) (n : Nat)
    (valid : (wide = true ∧ n = 64) ∨ (wide = false ∧ (n = 8 ∨ n = 16 ∨ n = 32))) (a : BitVec 64) :
    (subWord wide 0 a).toNat % n = (n - a.toNat % n) % n := by
  rcases valid with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩
  · change ((0#64 - a).setWidth 64).toNat % 64 = (64 - a.toNat % 64) % 64
    simp
    have := a.isLt
    omega
  all_goals
    change ((0#32 - a.setWidth 32).setWidth 64).toNat % _ = _
    simp
    omega

private theorem right_neg {w : Nat} (x : BitVec w) (n k : Nat) (hw : 0 < w)
    (hk : k % w = (w - n % w) % w) : x.rotateRight k = x.rotateLeft n := by
  rw [BitVec.rotateRight_def, BitVec.rotateLeft_def, hk]
  have hn := Nat.mod_lt n hw
  by_cases hz : n % w = 0
  · simp [hz, BitVec.shiftLeft_eq_zero, BitVec.ushiftRight_eq_zero]
  · rw [Nat.mod_eq_of_lt (show w - n % w < w by omega), show w - (w - n % w) = n % w by omega]
    exact BitVec.or_comm _ _

private theorem small_word_shift (w n : Nat) (hw : w ≤ 16) (hn : n < w) (x : BitVec w) :
    ((x.setWidth 32 <<< (w - n) ||| x.setWidth 32 >>> n).setWidth w) = x.rotateRight n := by
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hn, BitVec.or_comm (x >>> n)]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have iw : i < 32 := by omega
  have sn : n + i < 32 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, iw, sn, show i - (w - n) < 32 by omega, decide_true, Bool.true_and]

private theorem shiftWord32 (op : Op) (x a : BitVec 64) :
    shiftWord op false x a = (op.shift (x.setWidth 32) (a.toNat % 32)).setWidth 64 := rfl

private theorem narrow_or {w : Nat} (h : w ≤ 64) (x y : BitVec 32) :
    (orWord false (x.setWidth 64) (y.setWidth 64)).setWidth w = (x ||| y).setWidth w := by
  change (((x.setWidth 64).setWidth 32 ||| (y.setWidth 64).setWidth 32).setWidth 64).setWidth w = _
  simp [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide), BitVec.setWidth_setWidth_of_le _ h]

private theorem smallRotateOut_eval (m : Mask) (left : Bool) (s : Arm.ArmState) (a : Expr) :
    ((smallRotateOut m left a).eval s).setWidth (2 ^ m.bits) =
      (SourceOp.rotate left).eval ((xreg 0 s).setWidth (2 ^ m.bits)) (a.eval s) := by
  let amt := if left then subWord false 0 (a.eval s) else a.eval s
  let r := amt.toNat % 2 ^ m.bits
  let w := 2 ^ m.bits
  let x := (xreg 0 s).setWidth w
  have hw : w ≤ 16 := by cases m <;> decide
  have hp : 0 < w := by cases m <;> decide
  have hr : r < w := Nat.mod_lt _ hp
  have hmask : ((m.eval amt).toNat % 32) = r := by
    cases m <;> simp only [Mask.eval, Mask.bits, r, BitVec.toNat_setWidth] <;> omega
  have hcomp : (subWord false 0 (subWord false (m.eval amt) (widthWord m))).toNat % 32 = w - r := by
    let v := m.eval amt
    let k := widthWord m
    change ((0#32 - ((v.setWidth 32 - k.setWidth 32).setWidth 64).setWidth 32).setWidth 64).toNat % 32 = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
    cases m <;> simp [v, k, Mask.eval, Mask.bits, widthWord, w, r, BitVec.toNat_sub] <;> omega
  have hdata : ((m.ext.eval (xreg 0 s)).setWidth 32) = x.setWidth 32 := by
    cases m <;> simp [Mask.ext, Mask.bits, Ext.eval, Ext.signed, Ext.bits, x, w,
      BitVec.setWidth_setWidth_of_le]
  have lift : (if left then Expr.sub false .zero a else a).eval s = amt := by
    cases left <;> rfl
  simp only [smallRotateOut, Expr.eval, lift]
  change (orWord false (shiftWord .left false (m.ext.eval (xreg 0 s))
      (subWord false 0 (subWord false (m.eval amt) (widthWord m))))
      (shiftWord .right false (m.ext.eval (xreg 0 s)) (m.eval amt))).setWidth w = _
  rw [shiftWord32, shiftWord32, hmask, hcomp, hdata, narrow_or (by omega)]
  simp only [Op.shift]
  rw [small_word_shift w r hw hr x]
  cases left
  · rfl
  · apply right_neg _ _ _ hp
    rw [Nat.mod_eq_of_lt hr]
    change r = (w - (a.eval s).toNat % w % w) % w
    rw [Nat.mod_mod]
    have hv : (false = true ∧ w = 64) ∨ (false = false ∧ (w = 8 ∨ w = 16 ∨ w = 32)) := by
      cases m <;> decide
    exact neg_mod false w hv (a.eval s)

theorem narrowRotateOut_eval (w : Width) (left : Bool) (s : Arm.ArmState) (a : Expr) :
    ((narrowRotateOut w left a).eval s).setWidth w.bits =
      (SourceOp.rotate left).eval ((xreg 0 s).setWidth w.bits) (a.eval s) := by
  cases w with
  | b8 => exact smallRotateOut_eval .low3 left s a
  | b16 => exact smallRotateOut_eval .low4 left s a
  | b32 =>
    cases left
    · simp [narrowRotateOut, Expr.eval, rorWord, Width.bits, Width.ty, Clif.Ty.width, Sz,
        SourceOp.eval, SourceOp.apply, BitVec.setWidth_setWidth_of_le]
    · have h := right_neg ((xreg 0 s).setWidth 32) (a.eval s).toNat
        (subWord false 0 (a.eval s)).toNat (by decide) (neg_mod false 32 (by decide) (a.eval s))
      simpa [narrowRotateOut, Expr.eval, rorWord, Width.bits, Width.ty, Clif.Ty.width, Sz,
        SourceOp.eval, SourceOp.apply, BitVec.setWidth_setWidth_of_le] using h
  | b64 =>
    cases left
    · simp [narrowRotateOut, Expr.eval, rorWord, Width.bits, Width.ty, Clif.Ty.width, Sz,
        SourceOp.eval, SourceOp.apply]
    · have h := right_neg (xreg 0 s) (a.eval s).toNat (subWord true 0 (a.eval s)).toNat
        (by decide) (neg_mod true 64 (by decide) (a.eval s))
      simpa [narrowRotateOut, Expr.eval, rorWord, Width.bits, Width.ty, Clif.Ty.width, Sz,
        SourceOp.eval, SourceOp.apply] using h
end E2E.I128Shift
