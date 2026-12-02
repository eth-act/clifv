import FV.Backend.Proof.LowerLoopCode

namespace Backend.Proof.Driver

set_option autoImplicit false

/-- The final driver map must send each source result and its returned virtual
register to the same location. A physical result requires an extra copy and is
not covered by the alias-only statement contract. -/
def nativeReceiptAliasesB (d : DState) (info : IInfo) (r : LowerStmtReceipt) : Bool :=
  let resolve := lowerFunction.resolve d.alias (d.alias.size + 1)
  (info.results.isEmpty || info.results.length == r.results.length) &&
    (info.results.zip r.results).all fun (dest, regs) =>
      match regs with
      | [.vreg src c] => decide (resolve (.vreg dest c) = resolve (.vreg src c))
      | _ => false

theorem nativeReceiptAliasesB_sound {d : DState} {info : IInfo} {r : LowerStmtReceipt}
    (h : nativeReceiptAliasesB d info r = true) :
    (info.results = [] ∨ info.results.length = r.results.length) ∧
    ∀ (i dest src : Nat) (c : RegClass), info.results[i]? = some dest →
      r.results[i]? = some [Reg.vreg src c] →
      lowerFunction.resolve d.alias (d.alias.size + 1) (.vreg dest c) =
        lowerFunction.resolve d.alias (d.alias.size + 1) (.vreg src c) := by
  simp only [nativeReceiptAliasesB, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.isEmpty_iff] at h
  refine ⟨h.1, fun i dest src c hd hs => ?_⟩
  have hm : (dest, [Reg.vreg src c]) ∈ info.results.zip r.results :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hd, hs⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp h.2 _ hm)

/-- Source body statements in the driver's block and statement order.
Terminators and synthetic edge blocks do not contribute body receipts. -/
def nativeSourceStmts (f : Clif.Function) : List (Nat × Clif.Stmt) :=
  f.blocks.zipIdx.flatMap fun (b, bi) => b.body.map fun s => (bi, s)

/-- Bind every recorded result receipt to the original source body. Neither
a missing receipt nor an extra receipt is a valid checked run. -/
def nativeSourceReceiptsB (f : Clif.Function) (ctx : Ctx) (d : DState) : Bool :=
  let stmts := nativeSourceStmts f
  (stmts.length == d.receipts.size) &&
    (stmts.zip d.receipts.toList).all fun ((bi, stmt), r) =>
      (bi == r.block) && (match ctx.insts[r.inst]? with
      | some info => decide (info.clif = some stmt.inst) &&
          decide (info.results = stmt.results) && nativeReceiptAliasesB d info r
      | none => false)

theorem nativeSourceReceiptsB_sound {f : Clif.Function} {ctx : Ctx} {d : DState}
    (h : nativeSourceReceiptsB f ctx d = true) {i bi : Nat} {stmt : Clif.Stmt}
    (hs : (nativeSourceStmts f)[i]? = some (bi, stmt)) :
    ∃ r info, d.receipts[i]? = some r ∧ r.block = bi ∧ ctx.insts[r.inst]? = some info ∧
      info.clif = some stmt.inst ∧ info.results = stmt.results ∧ nativeReceiptAliasesB d info r = true := by
  simp only [nativeSourceReceiptsB, Bool.and_eq_true, beq_iff_eq] at h
  have hi : i < d.receipts.size := h.1 ▸ (List.getElem?_eq_some_iff.mp hs).1
  let r := d.receipts[i]
  have hr : d.receipts[i]? = some r := Array.getElem?_eq_getElem hi
  have hm : ((bi, stmt), r) ∈ (nativeSourceStmts f).zip d.receipts.toList :=
    List.mem_iff_getElem?.mpr ⟨i, List.getElem?_zip_eq_some.mpr ⟨hs, by simpa using hr⟩⟩
  have hh := List.all_eq_true.mp h.2 _ hm
  simp only [Bool.and_eq_true, beq_iff_eq] at hh
  cases hc : ctx.insts[r.inst]? with
  | none => simp [hc] at hh
  | some info =>
    simp only [hc, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact ⟨r, info, hr, hh.1.symm, hc, hh.2.1.1, hh.2.1.2, hh.2.2⟩

private def receiptOffsets (rs : Array LowerStmtReceipt) : Nat → Bool
  | 0 => true
  | i + 1 =>
    (match rs[i]?, rs[i + 1]? with
    | some a, some b => a.block != b.block || a.offset + a.after.emitted.size == b.offset
    | _, _ => false) && receiptOffsets rs i

/-- Two consecutive source statements in the same block must also be
consecutive in raw VCode. Empty bitcast receipts consume no instructions. -/
def nativeReceiptOffsetsB (rs : Array LowerStmtReceipt) : Bool :=
  receiptOffsets rs (rs.size - 1)

theorem nativeReceiptOffsetsB_sound {rs : Array LowerStmtReceipt}
    (h : nativeReceiptOffsetsB rs = true) {i : Nat} {a b : LowerStmtReceipt}
    (ha : rs[i]? = some a) (hb : rs[i + 1]? = some b) (hblock : a.block = b.block) :
    a.offset + a.after.emitted.size = b.offset := by
  have hi := (Array.getElem?_eq_some_iff.mp hb).1
  have aux : ∀ n, receiptOffsets rs n = true → i < n →
      a.offset + a.after.emitted.size = b.offset := by
    intro n
    induction n with
    | zero => intro _ hn; omega
    | succ n ih =>
      intro hn hil
      simp only [receiptOffsets, Bool.and_eq_true] at hn
      by_cases he : i = n
      · subst n
        simpa [ha, hb, hblock] using hn.1
      · exact ih hn.2 (by omega)
  exact aux _ h (by omega)

end Backend.Proof.Driver
