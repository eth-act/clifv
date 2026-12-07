import FV.E2E.BinCheck
import FV.Link.Layout
import FV.Link.Ld.DataDefs
import FV.Link.Ld.Write

/-! # The link spec's conditions on `lean-ld`'s plan: the definitions the executables run

`symHint`, `symsPlanB`, `tlsBoundB` and `Plan.specOkB`. The module doc and the theorems are in
`FV/Link/Ld/Spec.lean`. Kept free of proofs.
-/

namespace Link.Ld

open E2E E2E.Elf E2E.BinCheck E2E.LinkCheck Link

/-- The index of the first symbol of each name and value. -/
def symHint (syms : Array OutSym) : Std.HashMap (String × Nat) Nat :=
  (List.range syms.size).foldl (fun m k => match syms[k]? with
    | some s => m.insertIfNew (s.name, s.value) k
    | none => m) {}

/-- **Every link-map entry is a symbol of the plan** (name and value; self-call aliases
excepted). -/
def symsPlanB (I : LinkInput) (pl : Plan) : Bool :=
  let idx := symHint pl.syms
  I.addrs.all fun p => (I.aliases.lookup p.1).isSome ||
    match idx[(symName p.1, p.2)]?.bind (pl.syms[·]?) with
    | some s => s.name == symName p.1 && s.value == p.2
    | none => false

/-- **The link map's addresses have thread-pointer offsets below `2 ^ 32`.** -/
def tlsBoundB (P : LinkSpec) (pl : Plan) : Bool :=
  (0 :: P.addrs.map (·.2)).all fun v => decide (tlsBase pl.tlsAlign + v < 2 ^ 32)

/-- **The link spec's conditions on `lean-ld`'s plan**: the region in the `R E` segment's file
bytes, the link map's symbols, the TLS offsets, the CLIF data objects. -/
def Plan.specOkB (pl : Plan) (P : LinkSpec) : Bool :=
  pl.regionInB P.R P.size && symsPlanB P.input0 pl && tlsBoundB P pl &&
    dataPlanB P.input0 P.data pl (offsetOf pl.phdrs P.R) P.size

end Link.Ld
