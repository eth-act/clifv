import FV.E2E.DeadCleanupLinkCheck
import FV.E2E.LinkOutTDefs

/-! # The typed checker on the dead-cleanup pipeline's output: the definition the executables run

`OutOkTCleanup`. The theorems are in `FV/E2E/LinkOutCleanupT.lean`. Kept free of proofs.
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Backend.Proof.Driver

/-- **`OutOkTCleanup`**: the output checks of the dead-cleanup pipeline's results. -/
def OutOkTCleanup (I : LinkInput) : Bool := outOkTR I I.resultsCleanupT

end E2E.LinkCheck
