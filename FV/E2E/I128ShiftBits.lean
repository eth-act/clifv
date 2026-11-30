import FV.Opt.Proof.LegalShift

/-!
# Bitvector equations for the stock variable-shift sequences

The Arm shifts mask each register amount by the physical width. The wide sequence
uses amount bit 6 to select the half crossing, and two successive opposite shifts
encode the cross-word carry without a special case for a zero shift count.
-/

namespace E2E.I128Shift

inductive Op where
  | left | right | signed
  deriving DecidableEq, Repr

def Op.clif : Op → Clif.BinaryOp
  | .left => .ishl
  | .right => .ushr
  | .signed => .sshr

def Op.shift (op : Op) {w : Nat} (x : BitVec w) (n : Nat) : BitVec w :=
  match op with
  | .left => x <<< n
  | .right => x >>> n
  | .signed => x.sshiftRight n

def Op.eval (op : Op) {w v : Nat} (x : BitVec w) (a : BitVec v) : BitVec w :=
  op.shift x (a.toNat % w)

theorem Op.eval_clif (op : Op) {w v : Nat} (x : BitVec w) (a : BitVec v) :
    Clif.Sem.shift op.clif x a = op.eval x a := by
  cases op <;> rfl

private theorem low64_not (a : BitVec 64) :
    ((~~~(a.setWidth 32)).setWidth 64).toNat % 64 = 63 - a.toNat % 64 := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_not]
  omega

private theorem bit6 (a : BitVec 64) : a.getLsbD 6 = decide (64 ≤ a.toNat % 128) := by
  change a.toNat.testBit 6 = _
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  apply propext
  change a.toNat / 64 % 2 = 1 ↔ 64 ≤ a.toNat % 128
  omega

private theorem right_add {w : Nat} (x : BitVec w) (n m : Nat) :
    x >>> n >>> m = x >>> (n + m) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

def hiHalf (x : BitVec 128) : BitVec 64 := x.extractLsb' 64 64
def loHalf (x : BitVec 128) : BitVec 64 := x.extractLsb' 0 64

/-- The opposite shifts compute the carry between the two halves, with an identity
valid also when the effective shift is zero. -/
private theorem carryLeft (x a : BitVec 64) :
    Op.left.eval (x <<< (1 : Nat)) ((~~~(a.setWidth 32)).setWidth 64) =
      x <<< (64 - a.toNat % 64) := by
  rw [Op.eval, Op.shift, low64_not, ← BitVec.shiftLeft_add]
  congr 1
  omega

private theorem carryRight (x a : BitVec 64) :
    Op.right.eval (x >>> (1 : Nat)) ((~~~(a.setWidth 32)).setWidth 64) =
      x >>> (64 - a.toNat % 64) := by
  rw [Op.eval, Op.shift, low64_not, right_add]
  congr 1
  omega

private theorem mod_upper (a : BitVec 64) : a.toNat % 64 = a.toNat % 128 % 64 := by omega

private theorem join_of_halves {x : BitVec 128} {hi lo : BitVec 64}
    (high : hi = hiHalf x) (low : lo = loHalf x) : hi ++ lo = x := by
  subst hi lo
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [hiHalf, loHalf, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  split
  · simp_all
  · simp [show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- Evaluate the two halves of the variable-shift template, for all data and amount bits. -/
def widePair (op : Op) (hi lo a : BitVec 64) : BitVec 128 :=
  let inv := (~~~(a.setWidth 32)).setWidth 64
  let b := a.getLsbD 6
  match op with
  | .left =>
    let l := Op.left.eval lo a
    let h := Op.left.eval hi a ||| Op.right.eval (lo >>> (1 : Nat)) inv
    (if b then l else h) ++ (if b then 0 else l)
  | .right | .signed =>
    let l := Op.right.eval lo a ||| Op.left.eval (hi <<< (1 : Nat)) inv
    let h := op.eval hi a
    (if b then if op = .signed then hi.sshiftRight 63 else 0 else h) ++ (if b then h else l)

theorem widePair_eq (op : Op) (hi lo a : BitVec 64) : widePair op hi lo a = op.eval (hi ++ lo) a := by
  have amount := mod_upper a
  generalize eq : a.toNat % 128 = n at amount ⊢
  have hn : n < 128 := by omega
  have carry : a.toNat % 64 = if n < 64 then n else n - 64 := by
    split <;> omega
  have crossing : a.getLsbD 6 = decide (64 ≤ n) := by rw [bit6, eq]
  cases op <;> simp only [widePair] <;>
    (first | rw [carryRight] | rw [carryLeft]) <;>
    simp only [Op.eval, Op.shift, crossing, Nat.reduceAdd, eq] <;>
    apply join_of_halves
  all_goals
    simp only [loHalf, hiHalf, Opt.Legal.shl_lo, Opt.Legal.shl_hi, Opt.Legal.ushr_lo,
      Opt.Legal.ushr_hi, Opt.Legal.sshr_lo, Opt.Legal.sshr_hi, carry]
    by_cases h : n < 64
    · simp [h, show ¬ 64 ≤ n by omega]
    · simp [h, show 64 ≤ n by omega]

end E2E.I128Shift
