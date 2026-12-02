import FV.Backend.Proof.NativeReceiptAlias

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

private def fragmentMatches (body code : Array MInst) (k : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => decide (body[k + i]? = code[i]?) && fragmentMatches body code k i

private theorem fragmentMatches_at {body code : Array MInst} {k n : Nat}
    (h : fragmentMatches body code k n = true) {i : Nat} (hi : i < n) :
    body[k + i]? = code[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fragmentMatches, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : i = n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

/-- Tie a successful selector run to an exact contiguous range of emitted
VCode, leaving at least one instruction for the continuation. -/
def qMemFragmentB (vb : VBlock) (k : Nat) (code : Array MInst) : Bool :=
  decide (k + code.size < vb.insts.size) && fragmentMatches vb.insts code k code.size

theorem qMemFragmentB_sound {vb : VBlock} {k : Nat} {code : Array MInst}
    (h : qMemFragmentB vb k code = true) :
    (∀ (i : Nat) (hi : i < code.toList.length), vb.insts[k + i]? = some code.toList[i]) ∧
      k + code.size < vb.insts.size := by
  simp only [qMemFragmentB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  intro i hi
  have hj : i < code.size := by simpa using hi
  simpa [Array.getElem?_eq_getElem hj] using fragmentMatches_at h.2 hj

/-- Finalizing a block with the driver's register map preserves its checked
statement offsets, including the bound on the continuation. -/
theorem qMemFragmentB_mapRegs {vb : VBlock} {k : Nat} {code : Array MInst}
    (h : qMemFragmentB vb k code = true) (g : Reg → Reg) :
    qMemFragmentB
      { vb with insts := vb.insts.map (MInst.mapRegs g), branchArgs := vb.branchArgs.map g }
      k (code.map (MInst.mapRegs g)) = true := by
  simp only [qMemFragmentB, Bool.and_eq_true, decide_eq_true_eq, Array.size_map] at h ⊢
  refine ⟨h.1, ?_⟩
  have hm : ∀ i < code.size,
      (vb.insts.map (MInst.mapRegs g))[k + i]? = (code.map (MInst.mapRegs g))[i]? := by
    intro i hi
    simp only [Array.getElem?_map, fragmentMatches_at h.2 hi]
  have aux : ∀ n ≤ code.size, fragmentMatches (vb.insts.map (MInst.mapRegs g))
      (code.map (MInst.mapRegs g)) k n = true := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [fragmentMatches, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hm n (by omega), ih (by omega)⟩
  exact aux _ (by omega)

/-- Validate a recorded statement against its raw block before alias
finalization. Checking raw instructions avoids allocating a renamed copy. -/
def nativeReceiptCodeB (d : DState) (r : LowerStmtReceipt) : Bool :=
  match d.blocks[r.block]? with
  | some vb => qMemFragmentB vb r.offset r.after.emitted
  | none => false

/-- Check source coverage, aliases, adjacency, and every recorded code range. -/
def nativeBodyReceiptsB (f : Clif.Function) (ctx : Ctx) (d : DState) : Bool :=
  Driver.nativeSourceReceiptsB f ctx d && Driver.nativeReceiptOffsetsB d.receipts &&
    d.receipts.all (nativeReceiptCodeB d)

theorem nativeBodyReceiptsB_code {f : Clif.Function} {ctx : Ctx} {d : DState}
    (h : nativeBodyReceiptsB f ctx d = true) {i : Nat} {r : LowerStmtReceipt}
    (hr : d.receipts[i]? = some r) :
    ∃ vb, (finishLoweredVCode f d).blocks[r.block]? = some vb ∧
      qMemFragmentB vb r.offset
        (r.after.emitted.map (MInst.mapRegs (lowerFunction.resolve d.alias (d.alias.size + 1)))) = true := by
  have ⟨hi, he⟩ := Array.getElem?_eq_some_iff.mp hr
  simp only [nativeBodyReceiptsB, Bool.and_eq_true] at h
  have hc := Array.all_eq_true.mp h.2 i hi
  rw [he] at hc
  unfold nativeReceiptCodeB at hc
  cases hb : d.blocks[r.block]? with
  | none => simp [hb] at hc
  | some raw =>
    simp only [hb] at hc
    have hraw : (d.blocks ++ d.edges)[r.block]? = some raw := by
      rw [Array.getElem?_append_left (Array.getElem?_eq_some_iff.mp hb).1, hb]
    exact ⟨_, Driver.finishLoweredVCode_block f d hraw, qMemFragmentB_mapRegs hc _⟩

end E2E
