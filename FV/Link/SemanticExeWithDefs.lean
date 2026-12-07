import FV.E2E.SemanticStackBoundDefs
import FV.Link.ProductionImageWith

/-! # Closed correctness of the production executable attempt: the input the executables build

`input`. The theorems are in `FV/Link/SemanticExeWith.lean`.
-/
set_option autoImplicit false
namespace Link.SemanticCompilerWith
open E2E E2E.LinkCheck Backend

abbrev input (lower : ProductionLowering) (S : LinkSpec) (cleanup : Bool) : SemanticStackBound.CompilerInput :=
  {toLinkInput := S.inputProductionWith lower cleanup,cleanup,lower}

end Link.SemanticCompilerWith
