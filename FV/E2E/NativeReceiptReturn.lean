import FV.E2E.NativeReceiptCode
import FV.Backend.Proof.PairsC
import FV.Backend.Proof.VCodeSem

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

private theorem retOpsC_uses (ns : List (Nat × RegClass × Reg)) :
    (retOpsC ns).filter Operand.isUse = retOpsC ns := by
  apply List.filter_eq_self.mpr
  intro o ho
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ho
  rfl

/-- A checked native return reads precisely its pinned virtual operands, in
source order, without narrowing the abstract register values. -/
theorem nativeReturn_step {V W : Type} {sem : ISem V W}
    (hsem : ∀ pins us w, sem (.rets pins) us w = some ([], w, .ret))
    {f : Clif.Function} {vc : VCode} {g : Reg → Reg} {gn : Nat → Nat}
    (hg : ∀ n c, g (.vreg n c) = .vreg (gn n) c)
    {bi : Nat} {b : Clif.Block} {xs : List Nat} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : vc.blocks[bi]? = some vb)
    (hc : nativeReturnB f vc g bi = true) (ρ : Nat → V) (w : W) :
    let cs := (sigRets f.sig).map fun p => tyClass p.ty
    let ids := xs ++ sretRet f
    ∃ ps, retRegsK xs.length cs = some ps ∧
      VStep vc sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩)
        (.ret ((((ids.zip cs).zip ps).map fun q => ρ (gn q.1.1))) w) := by
  obtain ⟨_, ps, hps, hpins⟩ := nativeReturnB_sound hb ht hv hc
  dsimp only at hpins ⊢
  let ns := (((xs ++ sretRet f).zip ((sigRets f.sig).map fun p => tyClass p.ty)).zip ps).map
    fun ((x, c), p) => (gn x, c, p)
  have he : argPairsC ns =
      (((xs ++ sretRet f).zip ((sigRets f.sig).map fun p => tyClass p.ty)).map
        fun (x, c) => g (.vreg x c)).zip ps := by
    have zipMap (ys : List (Nat × RegClass)) (ps : List Reg) :
        argPairsC ((ys.zip ps).map fun ((x, c), p) => (gn x, c, p)) =
          (ys.map fun (x, c) => g (.vreg x c)).zip ps := by
      induction ys generalizing ps with
      | nil => rfl
      | cons q ys ih =>
        cases ps with
        | nil => rfl
        | cons p ps =>
          obtain ⟨x, c⟩ := q
          simp only [List.zip_cons_cons, List.map_cons, argPairsC] at ih ⊢
          rw [hg, ih]
    exact zipMap _ _
  rw [← he] at hpins
  refine ⟨ps, hps, VStep.step hv hpins (operands_retsC ns) (hsem _ _ _) ?_ ?_⟩
  · simp [filter_isDef_retOpsC]
  · simp only [List.toList_toArray]
    rw [retOpsC_uses]
    simp only [retOpsC, ns, List.map_map, Function.comp_def]
    exact VNext.ret rfl

end E2E
