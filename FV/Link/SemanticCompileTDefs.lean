/-! # The typed executable compiler on a Stock route: the error message the executables print

`outOkTSMsg`. The compiler and its theorems are in `FV/Link/SemanticCompileT.lean`.
-/

set_option autoImplicit false
namespace Link.SemanticCompilerWith

/-- The error of `attemptT` when its typed checks fail. -/
def outOkTSMsg : String :=
  "the typed checks on the Stock route's results fail (okRWithTSRI)"

end Link.SemanticCompilerWith
