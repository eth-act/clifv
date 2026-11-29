import FV.E2E.DeadCleanupFinal
import FV.E2E.VmctxLeaf

/-! The standard proved cleanup pipeline on a checked normalized `vmctx` leaf. -/

namespace E2E
open Backend Backend.Proof
open Clif.VmctxLeaf (normalize? normalized_of_check leaf_of_check instOk)

/-- The emitted artifact of the standard cleanup compiler on a checked normalized leaf
refines the *original* CLIF run. Entry, argument, memory, and trap hypotheses are about the
original source. The surrounding program and its callee signatures are not rewritten. -/
theorem backend_correct_vmctx_leaf {p : Clif.Program} {f g : Clif.Function} {k : Nat}
    {vc vcp : VCode} {rf : RFunc} {af : AFunc} {fa : FnAsm} {fb : FnBin}
    (hn : normalize? f = some g) (hsub : InSubset p g)
    (hc : CompiledCleanupAL g k vc vcp rf af fa fb)
    {X : ExtSem} {H : ArmHooks} {syms : String → Option Nat} {slotOff : Nat} {env : Clif.Env}
    {K : Nat} (hcov : FormsCovered ⟨fa.k, af.slotBase⟩ vcp)
    (hC : ∀ s, CalleeOk
      (frameW K (RAFrame.compute vcp rf).intBase (RAFrame.compute vcp rf).size af s) K X H vcp.CallSite)
    (hX : ∀ s, XCallsOk env (g.externs.map (·.2)) (fun sl cm w =>
      Rel.holds ⟨frameW K (RAFrame.compute vcp rf).intBase (RAFrame.compute vcp rf).size af s, syms,
        slotOff, (RAFrame.compute vcp rf).intBase⟩ g sl cm w) X)
    (hsym : ∀ n b, syms n = some b → X.sym n 0 = BitVec.ofNat 64 b)
    (hslot : af.slotBase = slotOff)
    {base ra : BitVec 64} {s w₀ : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hent : AbiEntry fb base ra s) (hres : StackAvail K af s) (hbe : BodyEntry af s w₀)
    (hargs : ArgsIn f.sig args s) (hcs : ClifEntry f args cs)
    (hrel : Rel.holds ⟨frameW K (RAFrame.compute vcp rf).intBase (RAFrame.compute vcp rf).size af s,
      syms, slotOff, (RAFrame.compute vcp rf).intBase⟩ f cs.frame.slots cs.mem w₀)
    (htr : TrapsExplicit env p cs) (fuel : Nat) :
    ArmRefines fb base ra (ArmStepX X H fa) s (Clif.runLoop env p fuel cs) := by
  obtain ⟨b, _, hbs, hret, hb⟩ := leaf_of_check hn
  have hblocks : g.blocks = [b] := by rw [normalized_of_check hn]; exact hbs
  have safe := List.all_eq_true.mp hb
  have hnoTry : ¬ ∃ B ∈ g.blocks, B.term.isTry = true := by
    simp [hblocks, hret, Clif.Terminator.isTry]
  have hnoTls : hasTls g = false := by
    rw [hasTls, hblocks]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨st, hm, hi⟩ := List.any_eq_true.mp h
    cases hst : st.inst <;> simp [hst] at hi
    have hs := safe st hm
    rw [hst] at hs
    cases hs
  have hnoInd : indSigs g = [] := by
    simp [indSigs, hblocks, hret]
    intro st hm
    cases hi : st.inst <;> simp [hi]
    have hs := safe st hm
    rw [hi] at hs
    cases hs
  apply VmctxLeaf.armRefines_of_check hn hcs
  refine backend_correct_final_cleanup_exL hsub hc hcov hC
    (fun h => (hnoTry h).elim) (fun h => by rw [hnoTls] at h; cases h) hX ?_ hsym hslot
    hent hres hbe ((VmctxLeaf.argsIn_iff hn args s).2 hargs) (VmctxLeaf.clifEntry_of_check hn hcs)
    ((VmctxLeaf.holds_iff hn _ _ _ _).2 hrel) (VmctxLeaf.trapsExplicit_of_check hn hcs htr) fuel
  intro t
  rw [hnoInd]
  exact xCallsIndOk_nil _ _ _

end E2E
