import FV.Clif.Run

namespace E2E.HalfwordPlan

/-- An i32 sum of sign-extended halfwords, indexed by memory access order. -/
inductive Sum where
  | read (index : Nat)
  | add (lhs rhs : Sum)
  deriving DecidableEq, Repr

structure Plan where
  signedIndex : Bool
  offsets : List Int
  result : Sum
  deriving DecidableEq, Repr

def Plan.address (p : Plan) (base : BitVec 64) (index : BitVec 32) (off : Int) : BitVec 64 :=
  base + (if p.signedIndex then index.signExtend 64 else index.zeroExtend 64) + BitVec.ofInt 64 off

def Sum.eval (reads : List (BitVec 16)) : Sum → BitVec 32
  | .read i => (reads[i]?.getD 0).signExtend 32
  | .add lhs rhs => lhs.eval reads + rhs.eval reads

def Sum.reads : Sum → List Nat
  | .read i => [i]
  | .add lhs rhs => lhs.reads ++ rhs.reads

private theorem Sum.eval_eq_sum (values : List (BitVec 16)) (s : Sum) :
    s.eval values = (s.reads.map fun i => ((values[i]?.getD 0).signExtend 32)).sum := by
  induction s with
  | read i => simp [Sum.eval, Sum.reads]
  | add lhs rhs hl hr => simp [Sum.eval, Sum.reads, hl, hr, List.sum_append]

private theorem sum_perm {xs ys : List (BitVec 32)} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l =>
    simp only [List.sum_cons, ← BitVec.add_assoc, BitVec.add_comm b a]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Register allocation and selection may pick either order for a commutative sum,
but every term, including duplicates, must contribute the same number of times. -/
theorem Sum.eval_eq_of_sorted_reads {a b : Sum}
    (h : a.reads.mergeSort = b.reads.mergeSort) (values : List (BitVec 16)) :
    a.eval values = b.eval values := by
  have ha := (List.mergeSort_perm a.reads (· ≤ ·)).symm
  rw [h] at ha
  have hp := ha.trans (List.mergeSort_perm b.reads (· ≤ ·))
  rw [Sum.eval_eq_sum, Sum.eval_eq_sum]
  exact sum_perm (hp.map _)

end E2E.HalfwordPlan
