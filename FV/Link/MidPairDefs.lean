import FV.Opt.MidValCond

/-! # The mid-end validator's decision on a bundle: the definitions

`midPairB` and `midValidatedB`, which `lean-backend`, `lean-link` and `link-check` run. The module
doc and the soundness theorems are in `FV/Link/MidPair.lean`. Kept free of proofs.
-/

namespace Link

/-- **The per-function decision** (module doc): `g` is `f`, or the certificate and hints `emitC`
computes for the pair pass the re-check `checkCertC` against `f` after constant-phi removal. -/
def midPairB (f g : Clif.Function) : Bool :=
  decide (f = g) ||
    match Opt.MidVal.emitC (Opt.ConstPhi.run f) g with
    | .ok (c, h) => Opt.MidVal.checkCertC (Opt.ConstPhi.run f) g c h
    | .error _ => false

/-- **The decision on two programs' function lists**: pointwise `midPairB`, equal lengths. -/
def midValidatedB : List Clif.Function → List Clif.Function → Bool
  | [], [] => true
  | f :: fs, g :: gs => midPairB f g && midValidatedB fs gs
  | _, _ => false

end Link
