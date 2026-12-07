import FV.Link.DeadCleanupCompileTDefs
import FV.E2E.LinkOutCleanupTDefs
import FV.E2E.LinkScopeInputDefsT3

/-! # The shipped executable compiler with the decider-free typed scope: the definition

`Link.DeadCleanup.compileExeT3`, which `lean-link` runs. The module doc and the theorems are in
`FV/Link/DeadCleanupCompileT3.lean`. Kept free of proofs.
-/

namespace Link.DeadCleanup

set_option autoImplicit false

open E2E E2E.LinkCheck

/-- The error on an input outside `InScopeP` and `InScopeInT3`. -/
def outOfScopeT3Msg : String := "the input is outside the verified subset (InScopeP, InScopeInT3)"

/-- **The executable compiler with the decider-free typed scope**: `compileExe` on `InScopeP`;
on `InScopeInT3` the Lean linker followed by the output checks `OutOkTCleanup`. -/
def compileExeT3 (S : LinkSpec) (file0 : ByteArray) : Except String ByteArray :=
  if inScopePar S.input0 then leanLink S file0
  else if InScopeInT3 S.input0 then
    match leanLink S file0 with
    | .ok file => if OutOkTCleanup S.inputCleanup then .ok file else .error outOkTMsg
    | .error e => .error e
  else .error outOfScopeT3Msg

end Link.DeadCleanup
