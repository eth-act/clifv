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

private theorem nativeRetCount : ∀ (cs : List RegClass) (nx nv : Nat) (ps : List Reg),
    retRegsC cs nx nv = some ps → ps.length = cs.length := by
  intro cs
  induction cs with
  | nil => intro nx nv ps h; simpa [retRegsC] using congrArg (Option.map List.length) h.symm
  | cons c cs ih =>
    intro nx nv ps h
    cases c <;> simp only [retRegsC] at h
    all_goals
      split at h
      · obtain ⟨qs, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        simp [ih _ _ _ hq]
      · cases h

private theorem nativeRetCountK {k : Nat} {cs : List RegClass} {ps : List Reg}
    (h : retRegsK k cs = some ps) : ps.length = cs.length := by
  obtain ⟨rs, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [List.length_append, List.length_replicate, nativeRetCount _ _ _ _ hr, List.length_take]
  omega

/-- The checked return includes every source result, without zip truncation. -/
theorem nativeReturn_step_full {V W : Type} {sem : ISem V W}
    (hsem : ∀ pins us w, sem (.rets pins) us w = some ([], w, .ret))
    {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} {xs : List Nat} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : body.vcode.blocks[bi]? = some vb)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (ρ : Nat → V) (w : W) :
    VStep body.vcode sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩)
      (.ret ((xs ++ sretRet f).map
        (ρ ∘ nativeResolvedNum body.state.alias (body.state.alias.size + 1))) w) := by
  obtain ⟨hlen, _, _, _⟩ := nativeReturnB_sound hb ht hv hc
  obtain ⟨ps, hps, hstep⟩ :=
    nativeReturn_step hsem (nativeResolve_vreg body.state.alias (body.state.alias.size + 1))
      hb ht hv hc ρ w
  have hp := (nativeRetCountK hps).trans hlen.symm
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

/-- Bind finalized return operands to the original frame's result values. -/
theorem nativeReturn_source_values {V W : Type} {sem : ISem V W}
    (hsem : ∀ pins us w, sem (.rets pins) us w = some ([], w, .ret))
    {f : Clif.Function} (body : NativeCheckedBody f)
    {bi : Nat} {b : Clif.Block} {xs : List Nat} {vb : VBlock}
    (hb : f.blocks[bi]? = some b) (ht : b.term = .ret xs) (hv : body.vcode.blocks[bi]? = some vb)
    (hc : nativeReturnB f body.vcode
      (lowerFunction.resolve body.state.alias (body.state.alias.size + 1)) bi = true)
    (ρ : Nat → V) (w : W) {fr : Clif.Frame} {vals : List Clif.Val}
    (hvals : fr.getMany (xs ++ sretRet f) = .ok vals) (holds : Clif.Val → V → Prop)
    (hreg : ∀ x v, fr.regs x = some v →
      holds v (ρ (nativeResolvedNum body.state.alias (body.state.alias.size + 1) x))) :
    ∃ outs, VStep body.vcode sem (.run ⟨bi, vb.insts.size - 1, ρ, w⟩) (.ret outs w) ∧
      outs.length = vals.length ∧
      ∀ (i : Nat) v, vals[i]? = some v → ∃ a, outs[i]? = some a ∧ holds v a := by
  obtain ⟨hlen, hget⟩ := Driver.getMany_spec hvals
  refine ⟨_, nativeReturn_step_full hsem body hb ht hv hc ρ w, by simpa using hlen, ?_⟩
  intro i v hv
  have hi : i < (xs ++ sretRet f).length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨a, ha, he⟩ := hget i _ (List.getElem?_eq_getElem hi)
  rw [hv] at he
  cases he
  exact ⟨_, by simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, Function.comp_def],
    hreg _ _ ha⟩

/-- A checked result alias equates the two virtual-register indices used
by the actual finalized code. -/
theorem nativeReceiptResolvedAlias {d : DState} {info : IInfo} {r : LowerStmtReceipt}
    (h : Driver.nativeReceiptAliasesB d info r = true)
    {i dest src : Nat} {c : RegClass}
    (hd : info.results[i]? = some dest) (hs : r.results[i]? = some [Reg.vreg src c]) :
    nativeResolvedNum d.alias (d.alias.size + 1) dest =
      nativeResolvedNum d.alias (d.alias.size + 1) src := by
  have he := (Driver.nativeReceiptAliasesB_sound h).2 i dest src c hd hs
  rw [nativeResolve_vreg, nativeResolve_vreg] at he
  exact (Reg.vreg.inj he).1

theorem nativeResolvedNum_outside {d : DState} {n : Nat} (hn : d.alias.size ≤ n) :
    nativeResolvedNum d.alias (d.alias.size + 1) n = n := by
  unfold nativeResolvedNum
  rw [Driver.resolve_outside_alias _ _ _ _ hn]

end E2E
