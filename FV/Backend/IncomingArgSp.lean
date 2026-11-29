import FV.Backend.Asm

/-!
# Optional one-word sp-relative incoming argument loads (#959)

Run only after a frame and physical registers have been chosen. This variant deliberately keeps
both encodings to one instruction: it changes neither the program-counter increment nor the
scratch registers. Unencodable displacements and other fp accesses are left unchanged. The
register-level correspondence is in `FV/E2E/IncomingArgSp.lean`.
-/

namespace Backend.IncomingArgSp

/-- `memFinalize` can use an immediate, without a constant materialization. -/
def short (off : Int) (bytes : Nat) : Bool :=
  (simm9? off).isSome || (uimm12Scaled? off bytes).isSome

/-- Rewrite only the incoming argument area and only when both loads occupy one word. -/
def shortIncoming (frameSize : Nat) (off : Int) (bytes : Nat) : Bool :=
  decide (16 ≤ off) && short off bytes && short (frameSize + off) bytes

/-- The allocated load rewrite; stores and the frame record (`fp + 0/8`) are unchanged. -/
def instr (frameSize : Nat) : MInst → MInst
  | i@(.load op (.x d) (.fpOffset off) fl) =>
    if d ≤ 30 ∧ op ≠ .fpuLoad128 ∧ shortIncoming frameSize off op.bytes then
      .load op (.x d) (.spOffset (frameSize + off)) fl
    else i
  | i@(.fpuLoad sz (.v d) (.fpOffset off) fl) =>
    if d < 32 ∧ (sz = .size32 ∨ sz = .size64) ∧ shortIncoming frameSize off sz.bytes then
      .fpuLoad sz (.v d) (.spOffset (frameSize + off)) fl
    else i
  | i => i

/-- An optional allocated-function variant. No default producer calls it. -/
def rewrite (af : AFunc) : AFunc :=
  if af.frame then
    { af with blocks := af.blocks.map fun (l, code) => (l, code.map fun
        | .inst i => .inst (instr af.frameSize i)
        | a => a) }
  else af

/-- A rewritten block has the same label and instruction indices as the original. -/
theorem rewrite_at {af : AFunc} (hf : af.frame = true) {b k : Nat} {l : Label} {code : Array AInst}
    (hb : af.blocks[b]? = some (l, code)) {i : MInst} (hi : code[k]? = some (.inst i)) :
    ∃ code', (rewrite af).blocks[b]? = some (l, code') ∧
      code'[k]? = some (.inst (instr af.frameSize i)) := by
  simp [rewrite, hf, Array.getElem?_map, hb, hi]

-- The second case crosses from LDUR to the scaled LDR encoding.
example : (instr 32 (.load .uload32 (.x 0) (.fpOffset 16) default)).lines ⟨0, 0⟩ {} =
    .ok ([.ins (.load .uload32 (.x 0) (.unscaled .sp 48)) (Clif.MemFlags.trapCode default)], {}) := rfl
example : (instr 256 (.fpuLoad .size64 (.v 2) (.fpOffset 24) default)).lines ⟨0, 0⟩ {} =
    .ok ([.ins (.fpuLoad .size64 (.v 2) (.unsignedOffset .sp 280))
      (Clif.MemFlags.trapCode default)], {}) := rfl
example : instr 32 (.load .uload64 (.x 0) (.fpOffset 8) default) =
    .load .uload64 (.x 0) (.fpOffset 8) default := rfl
example : instr 32768 (.load .uload64 (.x 0) (.fpOffset 16) default) =
    .load .uload64 (.x 0) (.fpOffset 16) default := rfl

end Backend.IncomingArgSp
