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

end Backend.Proof.Driver
