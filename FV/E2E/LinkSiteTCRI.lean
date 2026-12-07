import FV.E2E.LinkSiteTCRIDefs
import FV.E2E.LinkOkTRI
import FV.E2E.OutFitsIDefs

/-! # The typed link checks over the externs a function invokes (#1086)

The link checks of `LinkSys.OkTRI` (`LinkOkTRI`): `linkChksTSR` (`LinkSiteTCR`) with
* `outFitsIWithB` (`OutFitsIDefs`): the `outFits` check for the program functions `g` calls
  directly (`calledNames`: its `call`/`try_call` declarations, `LinkCheck.calledRefs`), or for
  every one it declares when `g` has an indirect call (`indFreeB g = false`) (`outFitsIWithB_sound`);
* `indBCI`: `indBC` admitting a function with stack-passed parameters when every indirect-call
  signature of `g` with its parameter types has its parameter purposes (so the same locations,
  `locsOf_of_tys_purposes`; `indSigBI`, `indBCI_sound`);
* `indOutFitsB`: the stack-passed arguments of `g`'s indirect calls fit its outgoing area
  (`indOutFitsB_sound`);
* `linkChksTSRI`, and its indexed form `linkChksWithTSXRI` (`linkChksWithTSXRI_of`).
-/

namespace E2E.LinkCheck
open Backend Backend.Proof

set_option autoImplicit false

theorem mem_calledNames {g : Clif.Function} {n : String} :
    n ∈ calledNames g ↔ CallsN g n := by
  simp only [calledNames, List.mem_filterMap, Option.map_eq_some_iff, CallsN]

theorem outFitsIWithB_sound {F : String → Option Clif.Function} {g : Clif.Function} {ib : Nat}
    (h : outFitsIWithB F g ib = true) :
    ∀ e ∈ g.externs, (F e.2.name).isSome = true → (CallsN g e.2.name ∨ ¬ Clif.IndFree g) →
      outFitsB e.2.sig ib = true := by
  intro e he hs hinv
  simp only [outFitsIWithB, List.all_eq_true] at h
  have := h e he
  simp only [hs, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at this
  rcases this with ⟨hi, hc⟩ | hf
  · exfalso
    rcases hinv with hcn | hnf
    · exact hc (mem_calledNames.2 hcn)
    · exact hnf (indFreeB_sound hi)
  · exact hf

/-- Equal parameter types and purposes give equal argument locations. -/
theorem locsOf_of_tys_purposes {d t : Clif.Signature}
    (h1 : Clif.AbiParam.tys d.params = Clif.AbiParam.tys t.params)
    (h2 : Clif.AbiParam.purposes d.params = Clif.AbiParam.purposes t.params) :
    locsOf d = locsOf t := by
  have hd : sigArgLocs d = sigArgLocs t := by
    rw [← sigArgLocs_stripExt d, ← sigArgLocs_stripExt t, map_stripExt_eq h1 h2]
  unfold locsOf
  rw [hd]

theorem indSigBI_sound {sigs : List Clif.Signature} {t : Clif.Signature}
    (h : indSigBI sigs t = true) :
    ∃ bytes, sigParamBytes t = .ok bytes ∧ (bytes.length ≤ 8 ∨
      ∀ s ∈ sigs, Clif.AbiParam.tys t.params = Clif.AbiParam.tys s.params → locsOf s = locsOf t) := by
  unfold indSigBI at h
  cases hb : sigParamBytes t with
  | error e => rw [hb] at h; cases h
  | ok b =>
    rw [hb] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h
    refine ⟨b, rfl, h.imp id fun hall s hs ht => ?_⟩
    rcases hall s hs with hn | hp
    · exact absurd ht hn
    · exact locsOf_of_tys_purposes ht.symm hp

theorem indBCI_sound {P : Clif.Program} {S : String → Option Nat} {g : Clif.Function}
    (h : indBCI P S g = true) (hnf : ¬ Clif.IndFree g) :
    ∀ h' ∈ P.funcs, mayB S g h'.name = true →
      ((∃ sig ∈ indSigs g, LinkSys.IndSigMatch sig h') ∨
        (DeclN g h'.name ∧ ∃ sig ∈ indSigs g, LinkSys.IndTyMatch sig h')) →
      ∃ bytes, sigParamBytes h'.sig = .ok bytes ∧ (bytes.length ≤ 8 ∨
        ∀ sig ∈ indSigs g, LinkSys.IndTyMatch sig h' → locsOf sig = locsOf h'.sig) := by
  simp only [indBCI, Bool.or_eq_true, List.all_eq_true] at h
  rcases h with h | h2
  · exact absurd (indFreeB_sound h) hnf
  intro h' hh hd hm
  have hany : indSigB g h' = true := by
    simp only [indSigB, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
    rcases hm with ⟨sig, hs, hm⟩ | ⟨hdn, sig, hs, hm⟩
    · exact .inl ⟨sig, hs, hm⟩
    · exact .inr ⟨declB_of hdn, sig, hs, hm⟩
  have h2' := h2 h' hh
  rw [hd, hany] at h2'
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.false_eq_true, false_or] at h2'
  exact indSigBI_sound h2'

theorem indOutFitsB_sound {g : Clif.Function} {ib : Nat} (h : indOutFitsB g ib = true) :
    ∀ sig ∈ indSigs g, ∀ (i off : Nat) (p : Clif.AbiParam),
      (locsOf sig)[i]? = some (.stack off) → sig.params[i]? = some p → off + p.ty.bytes ≤ ib :=
  fun sig hs _ _ _ hl hp => outFitsB_sound (List.all_eq_true.1 h sig hs) hl hp

end E2E.LinkCheck
