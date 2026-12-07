import FV.E2E.DeadCleanupLinkCheckTDefs
import FV.Link.Compile
import FV.Link.DeadCleanupCompileTFastDefs

/-! # The shipped executable compiler with the typed scope: the definition

`Link.DeadCleanup.compileExeT` and its error messages, which `lean-link` runs. The module doc and
the theorems are in `FV/Link/DeadCleanupCompileT.lean`. Kept free of proofs.
-/

namespace Link.DeadCleanup
set_option autoImplicit false
open E2E E2E.LinkCheck

/-- The error on a typed input whose `leanLink` output fails `OutOkTCleanup`. -/
def outOkTMsg : String := "the typed input's compiled code fails the output checks (OutOkTCleanup)"

/-- The error on an input outside `InScopeP` and `InScopePT`. -/
def outOfScopeTMsg : String := "the input is outside the verified subset (InScopeP, InScopePT)"

/-- The error on a typed-`try_call` input whose `leanLink` output fails the dead-cleanup
checker. -/
def outOkTCMsg : String :=
  "the typed input's compiled code fails the dead-cleanup checker (okBCleanupT)"

/-- **The executable compiler with the typed scope**: `compileExe` on `InScopeP`; on
`InScopePT` the Lean linker followed by the output checks `OutOkTCleanup`. Both typed checks are
evaluated in their std-sized forms (`inScopePTPar`, `outOkTFast`: hash maps, the pipeline once
in parallel; equal to `InScopePT`, `OutOkTCleanup S.inputCleanup`, S11e6). -/
def compileExeT (S : LinkSpec) (file0 : ByteArray) : Except String ByteArray :=
  if inScopePar S.input0 then leanLink S file0
  else if inScopePTPar S.input0 then
    match leanLink S file0 with
    | .ok file => if outOkTFast S then .ok file else .error outOkTMsg
    | .error e => .error e
  else
    match leanLink S file0 with
    | .ok file =>
      if okBCleanupTFast S.inputCleanup then .ok file else .error outOkTCMsg
    | .error e => .error e

end Link.DeadCleanup
