import FV.Link.Ld.Build
import FV.Link.Ld.Layout
import FV.Link.Ld.Resolve
import FV.Link.Ld.SpecDefs

/-! # The link spec at `lean-ld`'s plan: the definitions the executables run

`inSymsWith`, `firstVals`, `pinAddrWith`, `pinAddr`, `pinOutside`, `LinkSpec.atSyms` and
`specPreB`. The module doc and the theorems are in `FV/Link/Ld/SpecTotal.lean`. Kept free of
proofs.
-/

namespace Link.Ld

open E2E E2E.Elf E2E.BinCheck E2E.LinkCheck Link

/-- A link-map entry is one of the plan's symbols, found with the hint `idx` (`symHint`, built
once per plan). -/
def inSymsWith (idx : Std.HashMap (String × Nat) Nat) (pl : Plan) (p : String × Nat) : Bool :=
  match idx[(symName p.1, p.2)]?.bind (pl.syms[·]?) with
  | some s => s.name == symName p.1 && s.value == p.2
  | none => false

/-- The value of the first symbol of each name. -/
def firstVals (syms : Array OutSym) : Std.HashMap String Nat :=
  syms.foldl (fun m s => m.insertIfNew s.name s.value) {}

/-- `pinAddr` with the tables `h` (`symHint`) and `fv` (`firstVals`). -/
def pinAddrWith (h : Std.HashMap (String × Nat) Nat) (fv : Std.HashMap String Nat) (n : String) (a : Nat) :
    Option Nat :=
  if h.contains (symName n, a) then some a else fv[symName n]?

/-- **An address from the plan's symbols** for the link-map name `n` with hint `a`: `a` when the
plan has a symbol `symName n` of value `a`, else the first symbol named `symName n`'s value. -/
def pinAddr (syms : Array OutSym) (n : String) (a : Nat) : Option Nat :=
  pinAddrWith (symHint syms) (firstVals syms) n a

/-- The outside part's addresses from the plan's symbols (a name without one is left out; the
tables built once). -/
def pinOutside (syms : Array OutSym) (l : List (String × Nat)) : List (String × Nat) :=
  let h := symHint syms
  let fv := firstVals syms
  l.filterMap fun p => (pinAddrWith h fv p.1 p.2).map (p.1, ·)

/-- **The link spec at `lean-ld`'s plan's symbols** `syms`: the region's base the first
function's address there (`S.R` as the hint; `S.R` without one), the outside part's addresses
from them. -/
def _root_.Link.LinkSpec.atSyms (S : LinkSpec) (syms : Array OutSym) : LinkSpec :=
  { S with R := ((S.funcs.head?.map (·.func.name)).bind fun n => pinAddr syms n S.R).getD S.R,
           outside := pinOutside syms S.outside }

/-- **The link spec's conditions on `lean-ld`'s placement** (the plan of `layPre`'s entry,
pieces and symbols, as `layout` builds it): the region in the `R E` segment's file bytes, the
program part's link-map entries among the plan's symbols, the TLS offsets, the CLIF data objects
in the placed input sections. -/
def specPreB (P : LinkSpec) (o : Opts) (st : St) (g : GcOut) : Bool :=
  let L := layPre o st g
  match L.entry o st g, L.pieces o st g with
  | .ok e, .ok ps =>
    let pl := L.plan o e ps (L.syms o st g).1
    let idx := symHint pl.syms
    pl.regionInB P.R P.size && P.progAddrs.all (inSymsWith idx pl) && tlsBoundB P pl &&
      dataPlanB P.input0 P.data pl (offsetOf pl.phdrs P.R) P.size
  | _, _ => false

end Link.Ld
