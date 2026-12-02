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

/-- Project the number produced by the actual resolver, independently of its
class. This is a proof-side view of the same fuel-bounded map. -/
def nativeResolvedNum (a : Array (Option Nat)) (fuel n : Nat) : Nat :=
  match lowerFunction.resolve a fuel (.vreg n .int) with
  | .vreg d _ => d
  | _ => n

theorem nativeResolve_vreg (a : Array (Option Nat)) (fuel n : Nat) (c : RegClass) :
    lowerFunction.resolve a fuel (.vreg n c) = .vreg (nativeResolvedNum a fuel n) c := by
  induction fuel generalizing n c with
  | zero => rfl
  | succ fuel ih =>
    unfold nativeResolvedNum
    simp only [lowerFunction.resolve]
    split
    · rename_i d _
      rw [ih d c, ih d .int]
    · rfl

/-- The checked return includes every source result once the ABI placement's
arity agrees with the declared signature. -/
theorem nativeReturn_step_full {V W : Type} {sem : ISem V W}
    (hsem : ∀ pins us w, sem (.rets pins) us w = some ([], w, .ret))
    {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} {xs : List Nat} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : body.vcode.blocks[bi]? = some vb)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (hABI : ∀ ps, retRegsK xs.length ((sigRets f.sig).map fun p => tyClass p.ty) = some ps →
      ps.length = (xs ++ sretRet f).length)
    (ρ : Nat → V) (w : W) :
    VStep body.vcode sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩)
      (.ret ((xs ++ sretRet f).map
        (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1))) w) := by
  obtain ⟨hlen, _, _, _⟩ := nativeReturnB_sound hb ht hv hc
  obtain ⟨ps, hps, hstep⟩ :=
    nativeReturn_step hsem (nativeResolve_vreg body.state.alias (body.state.alias.size + 1))
      hb ht hv hc ρ w
  have hp := hABI ps hps
  have hl : ((xs ++ sretRet f).zip ((sigRets f.sig).map fun p => tyClass p.ty)).length ≤ ps.length := by
    simp [List.length_zip, hp, ← hlen]
  let g := ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1)
  have he :
      ((((xs ++ sretRet f).zip ((sigRets f.sig).map fun p => tyClass p.ty)).zip ps).map
        fun p => g p.1.1) = (xs ++ sretRet f).map g := by
    calc
      _ = (((((xs ++ sretRet f).zip ((sigRets f.sig).map fun p => tyClass p.ty)).zip ps).map
            Prod.fst).map Prod.fst).map g := by simp only [List.map_map, Function.comp_def]
      _ = _ := by rw [List.map_fst_zip hl, List.map_fst_zip (Nat.le_of_eq hlen)]
  rw [← he]
  exact hstep

end E2E
