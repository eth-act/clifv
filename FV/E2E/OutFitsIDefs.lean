import FV.E2E.LinkOwnFramesDefs

/-! # The `outFits` check over the invoked externs, without its contract (#1086, #1152)

`outFitsIWithB`, the `outFits` check of `LinkSys.OkTRI` (`LinkSiteTCRI`, `outFitsIWithB_sound`), and
`calledNames`, with the imports of `LinkOwnFramesDefs` only: `lean-backend` decides with them
whether the optimised function keeps link-check's `outFits` check (`FVTest/Backend/Main.lean`,
`outScopeLeB`, #1152) without loading the link contracts. -/

namespace E2E.LinkCheck

set_option autoImplicit false

/-- The names of the declarations `g` calls directly (`call`, `try_call`). -/
def calledNames (g : Clif.Function) : List String :=
  (calledRefs g).filterMap fun fn => (g.extern? fn).map (·.name)

/-- **The `outFits` check over the invoked externs**: every declaration of `g` naming a
function of `P` (`F`) that `g` calls directly, or every one when `g` has an indirect call, has
its stack-passed parameters in an outgoing area of `ib` bytes. -/
def outFitsIWithB (F : String → Option Clif.Function) (g : Clif.Function) (ib : Nat) : Bool :=
  let cn := calledNames g
  let ind := indFreeB g
  g.externs.all fun e => !(F e.2.name).isSome || (ind && !decide (e.2.name ∈ cn)) ||
    outFitsB e.2.sig ib

end E2E.LinkCheck
