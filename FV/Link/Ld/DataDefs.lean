import FV.Link.Image
import FV.Link.Ld.PlanProofDefs

/-! # The data check on the linker's plan: the definitions the executables run

`relBefore`, `relsFrom`, `itemsB`, `itemsLen`, `pieceFor`, `objPlanB`, `pieceHint`, `dataPlanB`, and
`relBefore_trans` (used by the `@[csimp]` equations of `FV/Link/Ld/DataFast.lean`). The module
doc and the theorems are in `FV/Link/Ld/Data.lean`.
-/

namespace Link.Ld

open E2E E2E.Elf E2E.BinCheck E2E.LinkCheck Link

/-- `r` patches bytes before `r'`'s. -/
def relBefore (r r' : Rel) : Bool := decide (r.off + relocWidth r.ty ≤ r'.off)

/-- The relocations of `rs` (in order) not ending at or before `k`. -/
def relsFrom (k : Nat) (rs : List Rel) : List Rel :=
  rs.dropWhile fun r => decide (r.off + relocWidth r.ty ≤ k)

/-- **A data object's items in a piece's input bytes `bs` from offset `k`**, `rs` the piece's
relocations not before `k`: a byte item is the input byte, unpatched; an address item is an
`ABS64` at its place with the link map's value (`am`: the link map's `addrMap`). -/
def itemsB (am : Std.HashMap String Nat) (bs : ByteArray) : Nat → List Rel → List Clif.DataItem → Bool
  | _, _, [] => true
  | k, rs, .byte b :: is =>
    let rs' := relsFrom k rs
    (match rs' with
     | [] => true
     | r :: _ => decide (k < r.off)) &&
    bs[k]?.map (·.toBitVec) == some b && itemsB am bs (k + 1) rs' is
  | k, rs, .addr n a :: is =>
    match relsFrom k rs with
    | [] => false
    | r :: rs' => r.off == k && r.ty == 257 &&
        BitVec.ofInt 64 (r.ri.S + r.ri.A) == BitVec.ofInt 64 ((am[n]?.getD 0 : Nat) + a) &&
        itemsB am bs (k + 8) rs' is

/-- The number of resolved bytes of data items (`itemsLen_eq`). -/
def itemsLen : List Clif.DataItem → Nat
  | [] => 0
  | .byte _ :: is => itemsLen is + 1
  | .addr _ _ :: is => itemsLen is + 8

/-- A piece holding `[a, a + len)`: the hint's (the piece starting at `a`), else the first. -/
def pieceFor (pa : Array Piece) (hint : Std.HashMap Nat Nat) (a len : Nat) : Option Piece :=
  let has (p : Piece) : Bool := decide (p.addr ≤ a) && decide (a + len ≤ p.addr + p.bytes.size)
  match hint[a]?.bind (pa[·]?) with
  | some p => if has p then some p else pa.find? has
  | none => pa.find? has

/-- **A CLIF data object in the plan** (`am`: the link map's `addrMap`; `off`, `n`: the region's
file offset and size). -/
def objPlanB (am : Std.HashMap String Nat) (pl : Plan) (pa : Array Piece)
    (hint : Std.HashMap Nat Nat) (off n : Nat) (o : Clif.DataObject) : Bool :=
  match am[o.name]? with
  | none => false
  | some a =>
    let len := itemsLen o.items
    len == 0 || (decide (a + len < 2 ^ 64) &&
      match pl.segs.find? (fun s => decide (s.vaddr ≤ a) && decide (a + len ≤ s.vaddr + s.memsz)) with
      | none => false
      | some s => (o.writable || notW s.ph) &&
        match pieceFor pa hint a len with
        | some p =>
          let y := p.fo + (a - p.addr)
          decide (p.addr ≤ a) && decide (a + len ≤ p.addr + p.bytes.size) &&
            decide (a + len ≤ s.vaddr + s.filesz) && decide (y = s.offset + (a - s.vaddr)) &&
            (decide (y + len ≤ off) || decide (off + n ≤ y)) && chainB relBefore p.rels &&
            itemsB am p.bytes (a - p.addr) p.rels o.items
        | none => decide (s.vaddr + s.filesz ≤ a) && o.items.all (· == .byte 0))

/-- The index of the first piece of positive size at each address. -/
def pieceHint (pa : Array Piece) : Std.HashMap Nat Nat :=
  (List.range pa.size).foldl (fun m k => match pa[k]? with
    | some p => if p.bytes.size == 0 then m else m.insertIfNew p.addr k
    | none => m) {}

/-- **The data check on the plan**: every CLIF data object of `D` is in the plan (`objPlanB`). -/
def dataPlanB (I : LinkInput) (D : List Clif.DataObject) (pl : Plan) (off n : Nat) : Bool :=
  let pa := pl.pieces.toArray
  D.all (objPlanB (addrMap I.addrs) pl pa (pieceHint pa) off n)

theorem relBefore_trans {r r' r'' : Rel} (h1 : relBefore r r' = true) (h2 : relBefore r' r'' = true) :
    relBefore r r'' = true := by
  simp only [relBefore, decide_eq_true_eq] at *
  omega

end Link.Ld
