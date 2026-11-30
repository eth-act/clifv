import FV.Backend.IncomingArgSp
import FV.Backend.Encode

/-!
# Rewrite incoming stack argument loads after final layout (#959)

The patch maps only instruction lines. It does not rerun allocation, branch relaxation, or
constant-pool placement. To replace a line, both the FP and SP operations must expand to one
word and the FP expansion must be precisely the original instruction. Trap annotations stay
on the original line. The caller supplies the frame size only for framed functions.
-/

namespace Backend.IncomingArgSp

private def fpImm? : AMode → Option Int
  | .unscaled (.x 29) o => some o
  | .unsignedOffset (.x 29) o => some o
  | _ => none

private def fpLoad? : Insn → Option MInst
  | .load op rd m => (fpImm? m).map fun o => .load op rd (.fpOffset o) default
  | .fpuLoad sz rd m => (fpImm? m).map fun o => .fpuLoad sz rd (.fpOffset o) default
  | _ => none

/-- A patch, with the allocated FP operation used to check the old and new encodings. -/
def linePatch? (ctx : FnCtx) (size : Nat) (x : Insn) : Option (MInst × Insn) := do
  let i ← fpLoad? x
  match i.lines ctx {}, (instr size i).lines ctx {} with
  | .ok ([.ins x₀ _], _), .ok ([.ins x₁ _], _) =>
      if x₀ = x ∧ x₁ ≠ x then some (i, x₁) else none
  | _, _ => none

/-- Labels, data, and trap annotations are byte-for-byte unchanged. -/
def patchLine (ctx : FnCtx) (size : Nat) : Line → Line
  | .ins x trap => .ins ((linePatch? ctx size x).elim x Prod.snd) trap
  | ln => ln

/-- An optional final-assembly producer. Ordinary emission never calls this function. -/
def patchLayout (slotBase size : Nat) (fa : FnAsm) : FnAsm :=
  { fa with lines := fa.lines.map (patchLine ⟨fa.k, slotBase⟩ size) }

theorem patchLine_size (ctx : FnCtx) (size : Nat) (ln : Line) :
    (patchLine ctx size ln).size = ln.size := by cases ln <;> rfl

/-- Each original line has exactly one successor at its original index. -/
theorem patchLayout_get (slotBase size : Nat) (fa : FnAsm) (j : Nat) :
    (patchLayout slotBase size fa).lines.toList[j]? =
      fa.lines.toList[j]?.map (patchLine ⟨fa.k, slotBase⟩ size) := by
  simp [patchLayout, List.getElem?_map]

/-- Every PC-relative label keeps its address, including aliases and pool labels. -/
theorem patchLayout_labels (slotBase size : Nat) (fa : FnAsm) :
    labelOffsets (patchLayout slotBase size fa).lines = labelOffsets fa.lines := by
  suffices ∀ (ls : List Line) off m,
      labelOffsets.go (ls.map (patchLine ⟨fa.k, slotBase⟩ size)) off m = labelOffsets.go ls off m by
    simpa [labelOffsets, patchLayout] using this fa.lines.toList 0 {}
  intro ls
  induction ls with
  | nil => intros; rfl
  | cons ln ls ih =>
    intro off m
    cases ln <;> simp [patchLine, labelOffsets.go, Line.size, ih]

/-- All instruction and data words retain their byte offsets. -/
theorem patchLayout_offset (slotBase size : Nat) (fa : FnAsm) (j : Nat) :
    lineOffset (patchLayout slotBase size fa).lines.toList j = lineOffset fa.lines.toList j := by
  rw [lineOffset, lineOffset]
  simp [patchLayout, ← List.map_take, List.map_map, Function.comp_def, patchLine_size]

/-- Produce the materialized result through the normal binary encoder. -/
def patchBinary (slotBase size : Nat) (fa : FnAsm) : Except String (FnAsm × FnBin) := do
  let f := patchLayout slotBase size fa
  return (f, ← f.layout)

/-- The two single-word expansions certified by `linePatch?`. -/
theorem linePatch_spec {ctx : FnCtx} {size : Nat} {x y : Insn} {i : MInst}
    (h : linePatch? ctx size x = some (i, y)) :
    ∃ t₀ t₁ ps₀ ps₁, i.lines ctx {} = .ok ([.ins x t₀], ps₀) ∧
      (instr size i).lines ctx {} = .ok ([.ins y t₁], ps₁) ∧ x ≠ y := by
  unfold linePatch? at h
  cases hfp : fpLoad? x with
  | none => simp [hfp, bind, Option.bind] at h
  | some k =>
    simp only [hfp, bind, Option.bind] at h
    split at h
    · rename_i x₀ tr₀ st₀ x₁ tr₁ st₁ h₀ h₁
      split at h
      · rename_i he
        obtain ⟨rfl, hne⟩ := he
        obtain ⟨rfl, rfl⟩ := Option.some.inj h
        exact ⟨tr₀, tr₁, st₀, st₁, h₀, h₁, Ne.symm hne⟩
      · cases h
    · cases h

end Backend.IncomingArgSp
