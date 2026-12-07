import FV.E2E.LinkCheck
import FV.E2E.GotFlow
import FV.Backend.ReturnPinCheck

/-! # The return-pin check on actual calls: the definitions

`LinkSys.returnPinSiteB` and `LinkSys.returnPinsB`, which the executables run. The theorems are
in `FV/E2E/CompiledProgramReturnPins.lean`. Kept free of proofs.
-/

namespace E2E
open Backend LinkCheck
set_option autoImplicit false

namespace LinkSys
variable (L : LinkSys)

/-- Check actual direct or indirect targets using the retained reachability and GOT boundary.

Since #1003 the check reads the call's **results** only, its first `h.sig.returns.length`
definitions: a call's definitions are its declared results followed, at a `try_call`, by the
exception payload registers x0, x1 that are not result registers (`Isel`'s `callRets`), and a
linked call supplies the declared results only (`LinkSys.progXWithPins`, #587). Checking the
payload definitions against the return pins as well rejected every `try_call` of an `sret`
function compiled by the Stock route (pins `[x8]`, definitions x0, x1): 2 of the survey's 18
executables. -/
def returnPinSiteB (g : Clif.Function) (info : CallInfo) : Bool :=
  match info.dest with
  | .sym n => match L.P.func? n with
    | some h => ReturnPinCheck.check (info.defs.take h.sig.returns.length) h (L.A h).vc
    | none => true
  | .reg (.vreg t .int) =>
    L.P.funcs.all fun h =>
      !indToB L.syms g h ||
      (match gotOf (L.A g).vcp t with | some n => h.name != n | none => false) ||
      decide ((regLocs h.sig).length ≠ info.uses.length) ||
      ReturnPinCheck.check (info.defs.take h.sig.returns.length) h (L.A h).vc
  | _ => true

/-- The compiler checks every actual call and try-call before it creates the program artifact. -/
def returnPinsB (g : Clif.Function) : Bool :=
  allInsts (L.A g).vcp (siteB (L.returnPinSiteB g))

end LinkSys
end E2E
