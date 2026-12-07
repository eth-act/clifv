import FV.E2E.BinCheck
import Std.Data.HashSet.Lemmas

/-! # The GOT check on the result table: the definitions the executables run

`ldrFormB`, `relocAtB`, `gotTabB`, `relocAddrs`, `gotTabFastB`, `gotPairs`, and the `@[csimp]`
equation `gotTabB_eq_fast` with the lemma `relocAtB_eq_contains` it is proved with. The module doc
and the soundness theorems are in `FV/E2E/GotTab.lean`.
-/

namespace E2E.GotTab

open Backend E2E.LinkCheck E2E.BinCheck Elf

/-- `x` is a 64-bit `ldr` with an unsigned offset (the form of `ldrW`). -/
def ldrFormB (x : BitVec 32) : Bool := x.toNat / 2 ^ 22 == 0x3e5

/-- `a` is a byte of a relocated word of the images `T`. -/
def relocAtB (T : List (Clif.Function × Art)) (a : BitVec 64) : Bool :=
  T.any fun e => e.2.fb.relocs.any fun r => (List.range 4).any fun i => a == wAt e.2 (r.offset + i)

/-- **`GotOk` on the result table `T`**: for every `adrGotPage` relocation of `T` whose words in
the excerpt are an `adrp` and an `ldr`, the 8 bytes of the slot they address (`gotOf`) are loaded,
`ro` or `relro`, and no relocated instruction byte. -/
def gotTabB (T : List (Clif.Function × Art)) (ex : Excerpt) : Bool :=
  match phdrs (exRd ex) with
  | some phs =>
    let m := memIn (exRd ex) phs
    T.all fun e => e.2.fb.relocs.all fun rl =>
      !decide (rl.type = .adrGotPage) ||
      match readN m 4 (wAt e.2 rl.offset), readN m 4 (wAt e.2 (rl.offset + 4)) with
      | some x0, some x1 =>
        !ldrFormB x1 ||
        (List.range 8).all fun i =>
          let a := BitVec.ofNat 64 (BinCheck.gotOf (wAt e.2 rl.offset).toNat x0 x1) + BitVec.ofNat 64 i
          (roB phs a || relroB phs a) && (m a).isSome && !relocAtB T a
      | _, _ => false
  | none => false

/-- The addresses of the relocated instruction bytes of the images `T` (`relocAtB`'s). -/
def relocAddrs (T : List (Clif.Function × Art)) : List Nat :=
  T.flatMap fun e => e.2.fb.relocs.flatMap fun r =>
    (List.range 4).map fun i => (wAt e.2 (r.offset + i)).toNat

theorem relocAtB_eq_contains (T : List (Clif.Function × Art)) (a : BitVec 64) :
    relocAtB T a = (Std.HashSet.ofList (relocAddrs T)).contains a.toNat := by
  rw [Std.HashSet.contains_ofList, Bool.eq_iff_iff, List.contains_iff_mem]
  simp only [relocAtB, relocAddrs, List.any_eq_true, List.mem_flatMap, List.mem_map,
    List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨e, he, r, hr, i, hi, rfl⟩
    exact ⟨e, he, r, hr, i, hi, rfl⟩
  · rintro ⟨e, he, r, hr, i, hi, h⟩
    exact ⟨e, he, r, hr, i, hi, (BitVec.eq_of_toNat_eq h).symm⟩

/-- `gotTabB` as the compiler runs it (`gotTabB_eq_fast`, `@[csimp]`, #1145): the relocated
bytes of `T` in a hash set built once (`relocAtB_eq_contains`), so that each byte of a slot is one
lookup instead of a scan of every relocation of the table. -/
def gotTabFastB (T : List (Clif.Function × Art)) (ex : Excerpt) : Bool :=
  match phdrs (exRd ex) with
  | some phs =>
    let m := memIn (exRd ex) phs
    let S := Std.HashSet.ofList (relocAddrs T)
    T.all fun e => e.2.fb.relocs.all fun rl =>
      !decide (rl.type = .adrGotPage) ||
      match readN m 4 (wAt e.2 rl.offset), readN m 4 (wAt e.2 (rl.offset + 4)) with
      | some x0, some x1 =>
        !ldrFormB x1 ||
        (List.range 8).all fun i =>
          let a := BitVec.ofNat 64 (BinCheck.gotOf (wAt e.2 rl.offset).toNat x0 x1) + BitVec.ofNat 64 i
          (roB phs a || relroB phs a) && (m a).isSome && !S.contains a.toNat
      | _, _ => false
  | none => false

@[csimp] theorem gotTabB_eq_fast : @gotTabB = @gotTabFastB := by
  funext T ex
  simp only [gotTabB, gotTabFastB, relocAtB_eq_contains]

/-- The number of GOT pairs (`adrGotPage` relocations whose second word is an `ldr`) `gotTabB`
checks (report only). -/
def gotPairs (T : List (Clif.Function × Art)) (ex : Excerpt) : Nat :=
  match phdrs (exRd ex) with
  | some phs =>
    let m := memIn (exRd ex) phs
    T.foldl (fun n e => e.2.fb.relocs.foldl (fun n rl =>
      if rl.type = .adrGotPage then
        match readN m 4 (wAt e.2 (rl.offset + 4)) with
        | some x1 => if ldrFormB x1 then n + 1 else n
        | none => n
      else n) n) 0
  | none => 0


end E2E.GotTab
