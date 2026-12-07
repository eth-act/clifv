import FV.E2E.StaticShareR
import FV.E2E.SemanticPipelineCheckTRIDefs

/-! # The static checks of `okRWithTSRI` from those of `okRWithTSR` (#1086)

`staticChksWithTSRI` is `staticChksWithTSR` with the indirect-call signatures checked as the typed
scope asks (`indSigsAbiOk`, entry 15; `staticChksWithTSRI_eq_set`). `link-check` evaluates
`staticChksWithTSR` once per function (`withTSROfNI`) and, for its `okRWithTSRI` candidate, sets
that entry.
-/

set_option autoImplicit false
namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

/-- The index of "subset: indirect-call signatures" in `staticChksWithTSR`. -/
def indSigsIdx : Nat := 15

/-- `staticChksWithTSR`'s list `l` of `g` with the indirect-call signatures checked by
`indSigsAbiOk`. -/
def withTSRIOfTSR (g : Clif.Function) (l : List (String × Bool)) : List (String × Bool) :=
  l.set indSigsIdx ("subset: indirect-call signatures", indSigsAbiOk g)

theorem staticChksWithTSRI_eq_set (stage : Clif.Function → VCode → VCode) (I : LinkInput)
    (g : Clif.Function) (r : Except String Art) :
    withTSRIOfTSR g (staticChksWithTSR stage I g r) = staticChksWithTSRI stage I g r := by
  simp only [withTSRIOfTSR, indSigsIdx, staticChksWithTSR, staticChksWithTSRI, List.set_cons_succ,
    List.set_cons_zero]

end E2E.LinkCheck
