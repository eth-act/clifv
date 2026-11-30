import FV.Backend.Regalloc

namespace Backend.MixedSpill

/-- Cranelift's sized slots are rounded to words, then the combined sized-slot
    and spill area is rounded to the AArch64 stack alignment. -/
structure Layout where
  outgoing : Nat
  explicitBytes : Nat
  spillWords : Nat
  saveBytes : Nat

def Layout.slotBase (l : Layout) : Nat := l.outgoing

def Layout.spillBase (l : Layout) : Nat := l.slotBase + alignTo l.explicitBytes 8

def Layout.spillOffset (l : Layout) (word : Nat) : Nat := l.spillBase + 8 * word

def Layout.saveBase (l : Layout) : Nat :=
  l.outgoing + alignTo (alignTo l.explicitBytes 8 + 8 * l.spillWords) 16

def Layout.total (l : Layout) : Nat := l.saveBase + l.saveBytes

private def width : RegClass → Nat
  | .int => 1
  | .float => 2

private def spillLocs (rf : RFunc) : List (Nat × RegClass) :=
  ((rf.blocks.toList.flatMap fun block => block.toList.flatMap RItem.locs).filterMap fun
    | .stack i cls => some (i, cls)
    | _ => none).eraseDups

private def rewrite (old : RAFrame) (l : Layout) (words : List (Nat × RegClass)) :
    AInst → List AInst
  | .inst (.load .uload64 r (.spOffset off) fl) =>
    if fl == trustedFlags then
      match words.find? (fun (i, cls) => cls == .int && off == old.intBase + 8 * i) with
      | some (i, _) => (slotLoadAt .int r (l.spillOffset i)).map .inst
      | none => [.inst (.load .uload64 r (.spOffset off) fl)]
    else [.inst (.load .uload64 r (.spOffset off) fl)]
  | .inst (.store .store64 r (.spOffset off) fl) =>
    if fl == trustedFlags then
      match words.find? (fun (i, cls) => cls == .int && off == old.intBase + 8 * i) with
      | some (i, _) => (slotStoreAt .int r (l.spillOffset i)).map .inst
      | none => [.inst (.store .store64 r (.spOffset off) fl)]
    else [.inst (.store .store64 r (.spOffset off) fl)]
  | .inst (.load .fpuLoad128 r (.spOffset off) fl) =>
    if fl == trustedFlags then
      match words.find? (fun (i, cls) => cls == .float && off == old.floatBase + 16 * i) with
      | some (i, _) => (slotLoadAt .float r (l.spillOffset i)).map .inst
      | none => [.inst (.load .fpuLoad128 r (.spOffset off) fl)]
    else [.inst (.load .fpuLoad128 r (.spOffset off) fl)]
  | .inst (.store .fpuStore128 r (.spOffset off) fl) =>
    if fl == trustedFlags then
      match words.find? (fun (i, cls) => cls == .float && off == old.floatBase + 16 * i) with
      | some (i, _) => (slotStoreAt .float r (l.spillOffset i)).map .inst
      | none => [.inst (.store .fpuStore128 r (.spOffset off) fl)]
    else [.inst (.store .fpuStore128 r (.spOffset off) fl)]
  | i => [i]

/-- Alternate allocation layout. Publication requires a certificate on the original
    source and resulting artifact; this function does not establish refinement. -/
def candidate (vc : VCode) (rf : RFunc) (af : AFunc) : Option AFunc := do
  guard (vc.slotBytes != 0 && rf.spillSlots != 0 && !rf.floatMove && vc.outgoing % 16 == 0)
  let words := spillLocs rf
  guard (!words.isEmpty && words.all fun (i, cls) =>
    i + width cls ≤ rf.spillSlots && words.all fun (j, cls') =>
      (i == j && cls == cls') || i + width cls ≤ j || j + width cls' ≤ i)
  let old := RAFrame.compute vc rf
  let l : Layout := ⟨vc.outgoing, vc.slotBytes, rf.spillSlots, clobberBytes rf.saved⟩
  guard (af.frameSize == old.total && af.slotBase == old.size)
  let blocks := af.blocks.map fun (label, body) => (label, (body.toList.flatMap (rewrite old l words)).toArray)
  pure { af with blocks, frameSize := l.total, slotBase := l.slotBase }

end Backend.MixedSpill
