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

/-- A successful native body check retains the exact lowering context and
the raw state that will be finalized into VCode. This is not ABI admission. -/
structure NativeCheckedBody (f : Clif.Function) where
  ctx : Ctx
  state : DState
  checked : nativeBodyReceiptsB f ctx state = true

def NativeCheckedBody.vcode {f : Clif.Function} (b : NativeCheckedBody f) : VCode :=
  finishLoweredVCode f b.state

/-- Capture and validate the statement receipts in a single lowering pass. -/
def lowerNativeCheckedBody (f : Clif.Function) : Except String (NativeCheckedBody f) := do
  let (ctx, d) ← lowerFunctionWithState true f Prod.mk true
  if h : nativeBodyReceiptsB f ctx d = true then
    pure ⟨ctx, d, h⟩
  else
    throw "native SIMD body receipt rejected"

/-- Each source body statement has an alias-checked receipt and an exact
fragment of the VCode returned by this checked lowering. -/
theorem NativeCheckedBody.statement {f : Clif.Function} (b : NativeCheckedBody f)
    {i bi : Nat} {stmt : Clif.Stmt} (hs : (Driver.nativeSourceStmts f)[i]? = some (bi, stmt)) :
    ∃ r info vb, b.state.receipts[i]? = some r ∧ r.block = bi ∧ b.ctx.insts[r.inst]? = some info ∧
      info.clif = some stmt.inst ∧ info.results = stmt.results ∧
      Driver.nativeReceiptAliasesB b.state info r = true ∧ b.vcode.blocks[bi]? = some vb ∧
      qMemFragmentB vb r.offset (r.after.emitted.map
        (MInst.mapRegs (lowerFunction.resolve b.state.alias (b.state.alias.size + 1)))) = true := by
  have h := b.checked
  simp only [nativeBodyReceiptsB, Bool.and_eq_true] at h
  obtain ⟨r, info, hr, hbi, hctx, hclif, hresults, halias⟩ :=
    Driver.nativeSourceReceiptsB_sound h.1.1 hs
  obtain ⟨vb, hblock, hcode⟩ := nativeBodyReceiptsB_code b.checked hr
  rw [hbi] at hblock
  exact ⟨r, info, vb, hr, hbi, hctx, hclif, hresults, halias, hblock, hcode⟩

/-- Check one native return against the original signature and the driver's
actual renaming. Vector values use the same class placement as scalar FP. -/
def nativeReturnB (f : Clif.Function) (vc : VCode) (resolve : Reg → Reg) (bi : Nat) : Bool :=
  match f.blocks[bi]?, vc.blocks[bi]? with
  | some b, some vb =>
    match b.term with
    | .ret xs =>
      let ids := xs ++ sretRet f
      let cs := (sigRets f.sig).map fun p => tyClass p.ty
      ids.length == cs.length &&
        (match retRegsK xs.length cs with
        | some ps =>
          let pins := ((ids.zip cs).map fun (x, c) => resolve (.vreg x c)).zip ps
          decide (vb.insts[vb.insts.size - 1]? = some (.rets pins))
        | none => false)
    | _ => false
  | _, _ => false

theorem nativeReturnB_sound {f : Clif.Function} {vc : VCode} {g : Reg → Reg}
    {bi : Nat} {b : Clif.Block} {xs : List Nat} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : vc.blocks[bi]? = some vb)
    (hc : nativeReturnB f vc g bi = true) :
    let cs := (sigRets f.sig).map fun p => tyClass p.ty
    let ids := xs ++ sretRet f
    ids.length = cs.length ∧
      ∃ ps, retRegsK xs.length cs = some ps ∧ vb.insts[vb.insts.size - 1]? =
        some (.rets (((ids.zip cs).map fun (x, c) => g (.vreg x c)).zip ps)) := by
  simp only [nativeReturnB, hb, hv, ht, Bool.and_eq_true, beq_iff_eq] at hc
  refine ⟨hc.1, ?_⟩
  split at hc
  · rename_i ps hp
    exact ⟨ps, hp, of_decide_eq_true hc.2⟩
  · simp at hc

end E2E
