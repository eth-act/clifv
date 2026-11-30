import FV.E2E.TypedProductionChecks
import FV.E2E.SemanticStackBoundTSRI

/-! `TypedProductionChecksR` for `LinkSys.OkTRI` (#1086): the same declarations with suffix `I`, over the
narrowed link premises (`LinkOkTRI`) and `okRWithTSRI`. -/

/-!
# `TypedProductionChecks` for `okRWithTSRI` (#753, stage R4)

The typed Stock checker's crate proofs (`lake exe link-check --lean`, typed Stock candidate) at the
compiler's typed checks with the register-guarded calls `okRWithTSRI` (suffix `R`): the per-slice
checks `fnsBProductionRI` (`chksWithTSRI`), `okRProductionRI_of_checks`, and the crate statements
`CrateStmtProduction` (`crate_correct_productionRI`, through `okRWithTSRI_soundTRI` and
`LinkSys.OkTRI`'s `backend_correct_program_budgetTRI`) and `StackStmtTS`
(`crate_correct_stackRI`, through `crate_correct_stackNTSRI`).
-/

namespace E2E.TypedProductionChecks
open Backend Backend.Proof Backend.Proof.Driver E2E.LinkCheck E2E.StackBound
set_option autoImplicit false
set_option Elab.async false
variable {lower : ProductionLowering}

/-- The per-function checks of `okRWithTSRI` (`chksWithTSRI`) of the functions `fs`, on the
results of the whole program. -/
def fnsBProductionRI (lower : ProductionLowering) (I : LinkInput) (cleanup : Bool)
    (fs : List FnInput) : Bool :=
  let R := I.resultsProductionWith lower cleanup
  fs.all fun fi => (chksWithTSRI (productionStage cleanup) I (progOf R) (tabOf R) fi.func
    (I.pipeProductionWith lower cleanup fi)).all (·.2)

theorem fnsBProductionRI_append (I : LinkInput) (cleanup : Bool) (a b : List FnInput) :
    fnsBProductionRI lower I cleanup (a ++ b) =
      (fnsBProductionRI lower I cleanup a && fnsBProductionRI lower I cleanup b) := by
  simp only [fnsBProductionRI,List.all_append]

theorem okRProductionRI_of_checks {I : LinkInput} {cleanup : Bool}
    (hg : SemanticChecksWith.globalBProduction lower I cleanup = true)
    (hf : fnsBProductionRI lower I cleanup I.funcs = true) :
    okRWithTSRI (productionStage cleanup) I (I.resultsProductionWith lower cleanup) = true := by
  unfold okRWithTSRI
  rw [Bool.and_eq_true]
  constructor
  · exact hg
  · simpa only [fnsBProductionRI,LinkInput.resultsProductionWith,List.all_map,
      Function.comp_def] using hf

/-- **`crate_correct_production` under `okRWithTSRI`**: the typed checks with the
register-guarded calls establish `LinkSys.OkTRI` (`okRWithTSRI_soundTRI`), and
`backend_correct_program_budgetTRI` at the budget `L.K` (`budget_KTRI`) gives the crate statement. -/
theorem crate_correct_productionRI (I : LinkInput) (cleanup : Bool)
    (hI : okRWithTSRI (productionStage cleanup) I (I.resultsProductionWith lower cleanup) = true)
    (n : String) : CrateStmtProduction lower I cleanup n :=
  fun B F hB hF f hf M _ _ _ _ _ hent hres hFeq hgfree himg hbe hargs hcs hsav hrel hpl htr =>
    have hL := okRWithTSRI_soundTRI (productionStage cleanup) (productionStage_cases cleanup)
      (I.resultsProductionWith_prepared lower cleanup) hI hB hF
    backend_correct_program_budgetTRI _ hL
      (κ := fun M _ => (ofRes I (I.resultsProductionWith lower cleanup) B F).K M)
      (LinkSys.budget_KTRI _ hL) (Clif.Program.func?_some hf).1 M hent hres hFeq hgfree himg hbe
      hargs hcs hsav hrel hpl htr

/-- **`crate_correct_stack` under `okBTSRI`** (`crate_correct_stackNTSRI`). -/
theorem crate_correct_stackRI {I : SemanticStackBound.CompilerInput}
    (hI : SemanticStackBound.okBTSRI I = true) {S : Nat}
    (hS : SemanticStackBound.stackB I = some S) (n : String) :
    SemanticStackBound.StackStmtTS I n := by
  intro B F hB hFI f hf
  have hf' : (progOf I.results).func? n = some f := hf
  have hn : SemanticStackBound.goodN I n = true := by
    unfold SemanticStackBound.goodN
    rw [hf']
    exact (SemanticStackBound.stackB_some hS).1 f (Clif.Program.func?_some hf').1
  exact SemanticStackBound.crate_correct_stackNTSRI hI hn B F hB hFI f hf

end E2E.TypedProductionChecks
