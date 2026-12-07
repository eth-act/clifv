import FV.E2E.SemanticPipelineCheckTRIDefs
import FV.Link.ProductionImageWith

/-! # Class-aware typed executable compilation for both production stages: the definitions

`outOkTSMsg`, `attempt`, `attemptFast` and the `@[csimp]` equation `attempt_eq_fast`, which
`lean-link` runs. The theorems are in `FV/Link/TypedCompileModes.lean`.
-/

set_option autoImplicit false
namespace Link.TypedCompilerWith
open E2E E2E.LinkCheck Backend
variable {lower : ProductionLowering}

/-- The error of `attempt` when its typed checks fail. -/
def outOkTSMsg : String :=
  "the typed checks on the Stock route's results fail (okRWithTSRI)"

/-- Keep either the raw or cleanup production stage under the class-aware typed checks with the
register-guarded calls over the invoked externs (`okRWithTSRI`, #1086; `okRWithTSR`, #753). -/
def attempt (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) (cleanup : Bool) :
    Except String ByteArray :=
  let I := S.inputProductionWith lower cleanup
  if okRWithTSRI (productionStage cleanup) I (I.resultsProductionWith lower cleanup) then
    leanLinkProductionWith lower S file0 cleanup
  else .error outOkTSMsg

/-- `attempt` with the Stock route's pipeline run once (`attempt_eq_fast`, `@[csimp]`; as
`SemanticCompilerWith.attemptTFast`). -/
def attemptFast (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) (cleanup : Bool) :
    Except String ByteArray :=
  let R := S.input0.resultsProductionWith lower cleanup
  if okRWithTSRI (productionStage cleanup) (S.input0.withDepth R) R then
    leanLinkWithResults S file0 (fun _ => R)
  else .error outOkTSMsg

@[csimp] theorem attempt_eq_fast : @attempt = @attemptFast := by
  funext lower S file0 cleanup
  have hl : leanLinkProductionWith lower S file0 cleanup =
      leanLinkWithResults S file0 (fun _ => S.input0.resultsProductionWith lower cleanup) :=
    leanLinkWithResults_congr S file0 (parResultsProductionWith_eq lower S.input0 cleanup)
  have hr : (S.input0.withDepth (S.input0.resultsProductionWith lower cleanup)).resultsProductionWith
      lower cleanup = S.input0.resultsProductionWith lower cleanup := rfl
  simp only [attempt, attemptFast, LinkSpec.inputProductionWith, hl, hr]

end Link.TypedCompilerWith
