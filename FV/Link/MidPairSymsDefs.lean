import FV.Link.MidPairDefs
import FV.Opt.MidValSyms

/-! # The mid-end validator's decision at the executable's symbol table: the definitions

`hoistCopy`, `midPairSymsB` and `midValidatedSymsB`, which the executables run. The module doc
and the soundness theorems are in `FV/Link/MidPairSyms.lean`. Kept free of proofs.
-/

namespace Link

/-- **The copy of `f` the hoisting mode accepts `g` against** (module doc), or `none`. -/
def hoistCopy (f g : Clif.Function) : Option Clif.Function :=
  match Opt.MidVal.emitC (Opt.ConstPhi.run f) g (hoist := true) with
  | .ok (c, h) => Opt.MidVal.symsCopy (Opt.ConstPhi.run f) g c h
  | .error _ => none

/-- **The per-function decision at the symbol table `syms`** (module doc). -/
def midPairSymsB (syms : String → Option Nat) (f g : Clif.Function) : Bool :=
  midPairB f g || match hoistCopy f g with
    | some f' => Opt.MidVal.globalsResolve f' syms
    | none => false

/-- **The decision on two programs' function lists at `syms`**: pointwise `midPairSymsB`, equal
lengths. -/
def midValidatedSymsB (syms : String → Option Nat) :
    List Clif.Function → List Clif.Function → Bool
  | [], [] => true
  | f :: fs, g :: gs => midPairSymsB syms f g && midValidatedSymsB syms fs gs
  | _, _ => false

end Link
