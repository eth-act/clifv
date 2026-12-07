import FV.Backend.Isel

/-! # The `try_call` signature condition: the definition the executables run

`tryRetsB`. The theorems are in `FV/Link/UnwCheckIn.lean`. Kept free of proofs.
-/

namespace Link.EhCheck.Complete

set_option autoImplicit false

open Backend

/-- **The `try_call` signatures of `f`**: each has at most two ABI returns (the call then
defines exactly x0 and x1, the payload registers, `tryUOk`). -/
def tryRetsB (f : Clif.Function) : Bool :=
  f.blocks.all fun B => match B.term with
    | .tryCall _ _ et | .tryCallIndirect _ _ et => match f.sigDecls.lookup et.sig with
      | some sig => decide ((sigRets sig).length ≤ 2)
      | none => true
    | _ => true

end Link.EhCheck.Complete
