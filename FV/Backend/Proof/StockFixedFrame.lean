import FV.Backend.Proof.RegallocLayout
import FV.Backend.MixedSpill

namespace Backend.MixedSpill
open Backend.Proof

/-- A spill of `words` consecutive slots is above every explicit slot and below
    the save area. This covers both one-word GPR and two-word SIMD spills. -/
theorem Layout.spillBounds (l : Layout) {i words : Nat} (h : i + words ≤ l.spillWords) :
    l.slotBase + l.explicitBytes ≤ l.spillOffset i ∧
      l.spillOffset i + 8 * words ≤ l.saveBase := by
  have hslots : l.explicitBytes ≤ alignTo l.explicitBytes 8 := by unfold alignTo; omega
  have hs := le_alignTo16 (alignTo l.explicitBytes 8 + 8 * l.spillWords)
  unfold Layout.spillOffset Layout.spillBase Layout.saveBase Layout.slotBase
  change l.explicitBytes ≤ alignTo l.explicitBytes 8 at hslots
  omega

/-- Distinct regalloc word ranges map to disjoint byte ranges; slot indices alone
    are insufficient when a SIMD value occupies two words. -/
theorem Layout.spillsSeparate (l : Layout) {i j w : Nat} (h : i + w ≤ j) :
    l.spillOffset i + 8 * w ≤ l.spillOffset j := by
  unfold Layout.spillOffset
  omega

example : let l : Layout := ⟨32, 24, 4, 16⟩
    l.spillOffset 0 = 56 ∧ l.spillOffset 2 = 72 ∧ l.saveBase = 96 ∧ l.total = 112 := by decide

end Backend.MixedSpill
