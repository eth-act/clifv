import FV.E2E.ProductionStackBound

/-! # Actual-output stack-bound adapters: the input the executables build

`CompilerInput`. The adapters and theorems are in `FV/E2E/SemanticStackBound.lean`.
-/
set_option autoImplicit false
namespace E2E.SemanticStackBound

abbrev CompilerInput := E2E.ProductionStackBound.CompilerInput

end E2E.SemanticStackBound
