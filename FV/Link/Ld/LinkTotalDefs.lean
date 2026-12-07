import FV.Link.Ld.Layout

/-! # `lean-ld`'s fit checks: the definitions the executables run

`Lay.skel` and `fitsB`. The module doc and the theorems are in `FV/Link/Ld/LinkTotal.lean`. Kept
free of proofs.
-/

namespace Link.Ld

/-- **The image skeleton of a placement**: the entry `e`, the plan's program headers, output
sections and symbols, and a zero body of the plan's size (no piece: no relocation applied). -/
def Lay.skel (L : Lay) (o : Opts) (st : St) (g : GcOut) (e : Nat) : Img :=
  let pl := L.plan o e [] (L.syms o st g).1
  { entry := e, phs := pl.phdrs, body := ⟨Array.replicate pl.size 0⟩, secs := pl.secs, syms := pl.syms }

/-- **The headers and tables of `lean-ld`'s output fit their fields** (`hdrFitsB`, `tabsFitB`),
decided on the placement's image skeleton (`Lay.skel`). -/
def fitsB (o : Opts) (st : St) (g : GcOut) : Bool :=
  match (layPre o st g).entry o st g with
  | .ok e => ((layPre o st g).skel o st g e).hdrFitsB && ((layPre o st g).skel o st g e).tabsFitB
  | .error _ => false

end Link.Ld
