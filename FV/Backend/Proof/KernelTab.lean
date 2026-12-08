import Lean.Elab.Tactic.Basic

/-!
# Kernel-checked table certificates: bit masks and grouped decisions

The `decide +kernel` certificates over the exported ISLE rule data (`*Check.lean`) test list
membership (`L.contains t`) and term lookups (`program.term? t`) many times per rule; in the
kernel each of them walks the list or array from its head. As bit masks they are `Nat.testBit`,
which the kernel evaluates on GMP numbers: `natMask L` has bit `t` set iff `t ∈ L`, and
`idxMask f l` has bit `i` equal to `f l[i]`.

A certificate split into one goal per table entry is checked as one kernel declaration per goal,
each of which evaluates the masks and the program data it reads again. `decide_groups n` checks
the goals `n` at a time instead (one `decide +kernel` on their conjunction): fewer evaluations,
and memory stays bounded, unlike one decision over the whole table.
-/

namespace Backend.Proof

/-- The bit mask of a list of naturals: bit `t` is set iff `t ∈ l`. -/
def natMask (l : List Nat) : Nat := l.foldr (fun t m => m ||| 1 <<< t) 0

theorem testBit_natMask : ∀ (l : List Nat) (u : Nat), (natMask l).testBit u = l.contains u
  | [], u => by simp [natMask]
  | t :: l, u => by
    have ih := testBit_natMask l u
    simp only [natMask, List.foldr_cons] at ih ⊢
    rw [Nat.testBit_or, ih, List.contains_cons, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_comm]
    by_cases h : u = t
    · subst h; simp
    · have h' : t ≠ u := Ne.symm h
      simp [h, h']

/-- The bit mask of the positions of a list where `f` holds: bit `i` is `f l[i]`. -/
def idxMask {α : Type} (f : α → Bool) : List α → Nat
  | [] => 0
  | a :: l => (if f a then 1 else 0) + 2 * idxMask f l

theorem testBit_idxMask {α : Type} (f : α → Bool) :
    ∀ (l : List α) (i : Nat), (idxMask f l).testBit i = ((l[i]?).map f).getD false
  | [], i => by simp [idxMask]
  | a :: l, 0 => by
    simp only [idxMask, Nat.testBit_zero]
    cases h : f a <;> simp [h]
  | a :: l, i + 1 => by
    rw [idxMask, Nat.testBit_succ, List.getElem?_cons_succ, ← testBit_idxMask f l i]
    congr 1
    cases f a <;> simp <;> omega

open Lean Meta Elab Tactic in
/-- `decide_groups n`: close the goals `n` at a time, each group by one `decide +kernel` on the
conjunction of its goals. -/
elab "decide_groups " n:num : tactic => do
  let mut gs ← getGoals
  while !gs.isEmpty do
    let grp := gs.take n.getNat
    gs := gs.drop n.getNat
    let some last := grp.getLast? | break
    let p ← last.withContext do
      let tys ← grp.mapM fun g => do instantiateMVars (← g.getType)
      let t :: rest := tys.reverse | throwError "decide_groups: empty group"
      let conj : Expr := rest.foldl (fun acc x => mkApp2 (mkConst ``And) x acc) t
      mkFreshExprMVar conj
    setGoals [p.mvarId!]
    evalTactic (← `(tactic| decide +kernel))
    let mut e := p
    for g in grp.dropLast do
      g.assign (← mkAppM ``And.left #[e])
      e ← mkAppM ``And.right #[e]
    last.assign e
  setGoals []

end Backend.Proof
