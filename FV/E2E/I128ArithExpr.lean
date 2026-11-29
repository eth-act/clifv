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
