import FV.E2E.CalleeWith
import FV.E2E.DeadCleanupLinkCheck
import FV.E2E.LinkIdxT
import FV.E2E.PipelineCheckTDefs

/-! # Typed copies of `FV.E2E.DeadCleanupLinkCheck`: the definitions the executables run

`okBCleanupT` and `okBCleanupTFast`. The theorems are in `FV/E2E/DeadCleanupLinkCheckT.lean`.
Kept free of proofs.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

def okBCleanupT (I : LinkInput) : Bool := okRWithT cleanupStage I I.resultsCleanup

/-- **`okBCleanupT` at the size of std**: the same checks with the hash-map context
(`LinkCtx.of`, built once), the program's declared names (`calleeSet`/`calleeWithB`), the
pipeline run once in parallel tasks (`I.resultsCleanup`, `Link.parMap_eq`), the per-function
checks evaluated in parallel tasks and the program's scans per call site indexed (`LinkIdx.of`,
`linkChksWithTI_of`, #1062). -/
def okBCleanupTFast (I : LinkInput) : Bool :=
  let R : Res := Link.parMap (fun fi => (fi.func, I.pipeCleanupOf fi)) I.funcs
  let P := progOf R
  let T := tabOf R
  let C := LinkCtx.of I P T
  let X := LinkIdx.of P C.ents
  let cs := calleeSet P
  let anyInd := P.funcs.any (!indFreeB ·)
  let sy := assocMap I.syms
  (globalChksWith C I P T).all (·.2) &&
    (Link.parMap (fun e => (staticChksWithT cleanupStage I e.1 e.2 ++
        linkChksWithTI C X P e.1 e.2 ++
        [("calleeInt", !calleeWithB (fun n => cs.contains n) anyInd (fun n => sy[n]?) e.1 ||
          e.1.sig.returns.all (·.ty.isInt))]).all (·.2)) R).all id

end E2E.LinkCheck
