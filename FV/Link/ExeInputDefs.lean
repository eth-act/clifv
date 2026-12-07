import FV.E2E.Elf
import FV.Link.Layout

/-! # The executable compiler's input conditions: the definitions the executables run

`LinkSpec.withSizes`, its parallel form `LinkSpec.withSizesPar` with the `@[csimp]` equation
`LinkSpec.withSizes_eq_par`, `LinkSpec.layoutOkB` and `tlsOkB`. The module doc, the other
conditions and the theorems are in `FV/Link/ExeInput.lean`.
-/

namespace Link

open E2E E2E.LinkCheck E2E.Elf Backend LinkSpec

/-- `S` with the names of its CLIF functions and the sizes `sz`. -/
def LinkSpec.withSizes (S : LinkSpec) (sz : List Nat) : LinkSpec :=
  { S with names := S.funcs.map (·.func.name), sizes := sz }

/-- `LinkSpec.withSizes` with the functions' names parsed in parallel tasks (`withSizes_eq_par`,
`@[csimp]`). -/
def LinkSpec.withSizesPar (S : LinkSpec) (sz : List Nat) : LinkSpec :=
  { S with names := parMap (·.func.name) S.funcs, sizes := sz }

@[csimp] theorem LinkSpec.withSizes_eq_par : @LinkSpec.withSizes = @LinkSpec.withSizesPar := by
  funext S sz
  simp only [LinkSpec.withSizes, LinkSpec.withSizesPar, parMap_eq]

/-- **The layout's conditions on the base and the outside part**: `R` is nonzero, word-aligned,
the region `[R, R + size)` is in the address space and holds no outside symbol. -/
def LinkSpec.layoutOkB (P : LinkSpec) : Bool :=
  decide (0 < P.R) && P.R % 4 == 0 && decide (P.R + P.size < 2 ^ 64) && clearOfB P.R P.size P.outside

/-- **The TLS offsets**: every address of the layout's link map, and `0` (the address of a name
outside it), has a thread-pointer offset (`file0` has a `PT_TLS` segment) below `2 ^ 32`. -/
def tlsOkB (P : LinkSpec) (phs : List Phdr) : Bool :=
  (0 :: P.addrs.map (·.2)).all fun v => match tpOff phs v with
    | some x => decide (x < 2 ^ 32)
    | none => false

end Link
