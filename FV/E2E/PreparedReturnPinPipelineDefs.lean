import FV.E2E.CompiledProgramReturnPinsDefs

/-! # Return compatibility on actual program metadata: the definition the executables run

`returnPinChecks`. The theorems are in `FV/E2E/PreparedReturnPinPipeline.lean`. Kept free of
proofs.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver
set_option autoImplicit false

/-- Return compatibility uses only actual program metadata, not the base environment or world. -/
def returnPinChecks (I : LinkInput) (R : Res) (g : Clif.Function) : Bool :=
  (ofRes I R closedBase (fun _ => False)).returnPinsB g

end E2E.LinkCheck
