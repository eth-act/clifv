import FV.E2E.I128OverflowBits

namespace E2E.I128Arith

/-- Ordinary caller-saved registers. Source expressions only refer to ABI argument registers. -/
abbrev Gpr := Fin 18

def Gpr.bits (a : Gpr) : BitVec 5 := BitVec.ofNat 5 a.val

inductive Expr where
  | input (n : Gpr)
  | imm (bits : BitVec 64)
  | sign (value : Expr)
  | lo (op : AddSub) (a b : Expr)
  | hi (op flagsOp : AddSub) (a b flagsA flagsB : Expr)
  | madd (a b acc : Expr)
  | mulHi (signed : Bool) (a b : Expr)
  | complement (value : Expr)
  | xor (a b : Expr)
  | overflow (cond : OverflowCond) (op lowOp : AddSub) (a b lowA lowB : Expr)
  deriving DecidableEq

def Expr.eval (entry : Arm.ArmState) : Expr → BitVec 64
  | .input r => xreg r entry
  | .imm b => b
  | .sign x => (x.eval entry).sshiftRight 63
  | .lo op a b => (op.low (a.eval entry) (b.eval entry)).1
  | .hi op flagsOp a b x y =>
    let c := (flagsOp.low (x.eval entry) (y.eval entry)).2.c
    (op.awc (a.eval entry) (b.eval entry) c).1
  | .madd a b acc => a.eval entry * b.eval entry + acc.eval entry
  | .mulHi signed a b => I128Arith.mulHi signed (a.eval entry) (b.eval entry)
  | .complement x => ~~~(x.eval entry)
  | .xor a b => a.eval entry ^^^ b.eval entry
  | .overflow cond op lowOp a b x y =>
    let c := (lowOp.low (x.eval entry) (y.eval entry)).2.c
    if cond.test (op.awc (a.eval entry) (b.eval entry) c).2 then 1 else 0

structure Pair where
  hi : Expr
  lo : Expr
  deriving DecidableEq

def Pair.eval (s : Arm.ArmState) (a : Pair) : BitVec 128 := a.hi.eval s ++ a.lo.eval s

def Pair.addSub (op : AddSub) (x y : Pair) : Pair :=
  ⟨.hi op op x.hi y.hi x.lo y.lo, .lo op x.lo y.lo⟩

theorem Pair.addSub_eval (op : AddSub) (x y : Pair) (s : Arm.ArmState) :
    (Pair.addSub op x y).eval s = op.math (x.eval s) (y.eval s) :=
  addSub_pair op _ _ _ _

def Pair.neg (x : Pair) : Pair := (Pair.mk (.imm 0#64) (.imm 0#64)).addSub .sub x

theorem Pair.neg_eval (x : Pair) (s : Arm.ArmState) : x.neg.eval s = -(x.eval s) := by
  rw [Pair.neg, Pair.addSub_eval]
  change (0#64 ++ 0#64) - x.eval s = _
  rw [BitVec.zero_append_zero, BitVec.zero_sub]

def Pair.complement (x : Pair) : Pair := ⟨.complement x.hi, .complement x.lo⟩

theorem Pair.complement_eval (x : Pair) (s : Arm.ArmState) : x.complement.eval s = ~~~(x.eval s) := by
  exact BitVec.not_append.symm

/-- Wrapping absolute value via the same sign mask in both words. -/
def Pair.abs (x : Pair) : Pair :=
  let mask := Expr.sign x.hi
  (Pair.mk (.xor x.hi mask) (.xor x.lo mask)).addSub .sub ⟨mask, mask⟩

private theorem sign_mask (x : BitVec 64) : x.sshiftRight 63 = if x.msb then ~~~0 else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have le : ¬ 64 ≤ i := by omega
  have hb : (x.sshiftRight 63).getLsbD i = x.msb := by
    simp only [BitVec.getLsbD_sshiftRight, le, decide_false, Bool.not_false, Bool.true_and]
    split
    · have h : i = 0 := by omega
      subst i
      exact (BitVec.msb_eq_getLsbD_last x).symm
    · rfl
  rw [hb]
  have hz : (0 : BitVec 64).getLsbD i = false := BitVec.getLsbD_zero
  cases hx : x.msb <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and, hz] <;> rfl

private theorem abs_mask (hi lo : BitVec 64) :
    let m := hi.sshiftRight 63 ++ hi.sshiftRight 63
    ((hi ++ lo) ^^^ m) - m = Clif.Sem.iabs (hi ++ lo) := by
  dsimp only
  have h : (hi ++ lo).msb = hi.msb := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append]
    rfl
  rw [Clif.Sem.iabs, h, sign_mask hi]
  cases hi.msb
  · simp
  · change ((hi ++ lo) ^^^ ((~~~0#64) ++ (~~~0#64))) -
      ((~~~0#64) ++ (~~~0#64)) = -(hi ++ lo)
    rw [show ((~~~0#64) ++ (~~~0#64)) = BitVec.allOnes 128 by decide, BitVec.xor_allOnes]
    generalize hi ++ lo = v
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_not, BitVec.toNat_neg]
    have := v.isLt
    omega

theorem Pair.abs_eval (x : Pair) (s : Arm.ArmState) :
    x.abs.eval s = Clif.Sem.iabs (x.eval s) := by
  rw [Pair.abs, Pair.addSub_eval]
  simpa only [Pair.eval, Expr.eval, AddSub.math, ← BitVec.xor_append] using abs_mask (x.hi.eval s) (x.lo.eval s)

def Pair.mul (a b : Pair) : Pair :=
  let lo := Expr.madd a.lo b.lo (.imm 0#64)
  if a.hi = .sign a.lo ∧ b.hi = .sign b.lo then
    ⟨.mulHi true a.lo b.lo, lo⟩
  else if a.hi = .imm 0#64 ∧ b.hi = .imm 0#64 then
    ⟨.mulHi false a.lo b.lo, lo⟩
  else
    ⟨.madd a.hi b.lo (.madd a.lo b.hi (.mulHi false a.lo b.lo)), lo⟩

theorem Pair.mul_eval (a b : Pair) (s : Arm.ArmState) :
    (a.mul b).eval s = a.eval s * b.eval s := by
  unfold Pair.mul
  split
  · rename_i h
    simp only [Pair.eval, Expr.eval, BitVec.add_zero]
    rw [h.1, h.2]
    simp only [Expr.eval, signed_pair]
    exact ext_mul_pair true _ _
  · split
    · rename_i h
      simp only [Pair.eval, Expr.eval, BitVec.add_zero]
      rw [h.1, h.2]
      simp only [Expr.eval, unsigned_pair]
      exact ext_mul_pair false _ _
    · simp only [Pair.eval, Expr.eval, BitVec.add_zero]
      exact full_mul_pair _ _ _ _

inductive Value where
  | word (x : Expr)
  | pair (x : Pair)

def Value.ty : Value → Clif.Ty
  | .word _ => .i64 | .pair _ => .i128

def Value.eval (s : Arm.ArmState) : (x : Value) → Clif.Val
  | .word x => ⟨.i64, x.eval s⟩
  | .pair x => ⟨.i128, x.eval s⟩

end E2E.I128Arith
