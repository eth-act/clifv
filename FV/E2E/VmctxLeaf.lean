import FV.Clif.VmctxLeaf
import FV.E2E.Statement

/-!
# Transport a checked `vmctx` leaf to the existing ABI theorem

Normalization preserves the exact AArch64 argument locations, stack-argument size and return
classification. The existing theorem still checks the normalized function against its usual
scope, including `sigAbiOk`; `armRefines_of_check` relates its output to the original leaf run.
-/

namespace Backend
open Clif.VmctxLeaf (param signature)

/-- The ordinary `vmctx` argument sizes and error cases are unchanged. -/
theorem sigArgs_vmctxLeaf (s : Clif.Signature) : sigArgs (signature s) = sigArgs s := by
  unfold sigArgs signature
  simp only [List.mapM_map]
  congr 1
  funext p
  cases p with
  | mk ty ext purpose => cases purpose <;> rfl

private theorem abiClasses_paramMap (ps : List Clif.AbiParam) (bytes : List Nat) :
    (((ps.map param).zip bytes).map fun p => (tyClass p.1.ty, p.2)) =
      ((ps.zip bytes).map fun p => (tyClass p.1.ty, p.2)) := by
  simp [List.zip_map_left, List.map_map, Function.comp_def]

private theorem ordinaryClasses_paramMap (ps : List Clif.AbiParam) (bytes : List Nat) :
    ((((ps.map param).zip bytes).filter (!·.1.purpose == .sret)).map fun p => (tyClass p.1.ty, p.2)) =
      (((ps.zip bytes).filter (!·.1.purpose == .sret)).map fun p => (tyClass p.1.ty, p.2)) := by
  simp [List.zip_map_left, List.filter_map, List.map_map, Function.comp_def]

private theorem sretLocStep_param (q : Array ArgLoc × List ArgLoc) (p : Clif.AbiParam) :
    sretLocStep q (param p) = sretLocStep q p := by
  simp [sretLocStep]

private theorem paramLocs_paramMap (ps : List Clif.AbiParam) (bytes : List Nat) :
    paramLocs (ps.map param) bytes = paramLocs ps bytes := by
  simp only [paramLocs, List.any_map, Function.comp_def, Clif.VmctxLeaf.param_sret,
    List.length_map, abiClasses_paramMap, ordinaryClasses_paramMap, List.foldl_map,
    sretLocStep_param]

/-- Byte sizes and placement of all parameters, including any separate `sret` slot, are unchanged. -/
theorem sigArgLocs_vmctxLeaf (sig : Clif.Signature) : sigArgLocs (signature sig) = sigArgLocs sig := by
  unfold sigArgLocs
  rw [sigArgs_vmctxLeaf]
  simp only [signature, paramLocs_paramMap]

private theorem findSret_paramMap (ps : List Clif.AbiParam) :
    (ps.map param).find? (·.purpose == .sret) = ps.find? (·.purpose == .sret) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk ty ext purpose => cases purpose <;> simp_all [List.find?_cons, param]

/-- Return parameters, including any hidden struct-return pointer, are unchanged. -/
theorem sigRets_vmctxLeaf (sig : Clif.Signature) : sigRets (signature sig) = sigRets sig := by
  unfold sigRets signature
  rw [findSret_paramMap]

end Backend

namespace E2E.VmctxLeaf
open Backend
open Clif.VmctxLeaf (normalize? normalized_of_check withFunction paramTys runLoop_eq_of_check)
open Clif.VmctxLeaf (ClosedFrame normalize instOk step_closed leaf_of_check)
open Backend.Proof.Driver (Reach)

/-- The normalized entry uses exactly the same argument locations as the original entry. -/
theorem argsIn_iff {f g : Clif.Function} (h : normalize? f = some g)
    (args : List Clif.Val) (s : Arm.ArmState) : ArgsIn g.sig args s ↔ ArgsIn f.sig args s := by
  rw [normalized_of_check h]
  unfold ArgsIn locsOf Clif.VmctxLeaf.normalize
  rw [sigArgLocs_vmctxLeaf]

/-- The source entry premise is preserved with the running function replaced. -/
theorem clifEntry_of_check {f g : Clif.Function} (h : normalize? f = some g)
    {args : List Clif.Val} {cs : Clif.State} (he : ClifEntry f args cs) :
    ClifEntry g args (withFunction cs g) := by
  rw [normalized_of_check h]
  exact ⟨he.callers, rfl, he.sig.trans (paramTys f.sig).symm, he.entry, he.slotIds⟩

/-- Normalization does not change the slot layout or memory relation at body entry. -/
theorem holds_iff {f g : Clif.Function} (h : normalize? f = some g) (Γ : Rel)
    (slots : List (Clif.SlotId × Nat)) (m : Clif.Mem) (w : Arm.ArmState) :
    Γ.holds g slots m w ↔ Γ.holds f slots m w := by
  rw [normalized_of_check h]
  rfl

private theorem reach_pullback {env : Clif.Env} {p : Clif.Program} {start finish : Clif.State}
    (hr : Reach env p start finish) : ∀ s, ClosedFrame s →
      start = withFunction s (normalize s.frame.func) →
        ∃ t, Reach env p s t ∧ finish = withFunction t (normalize t.frame.func) ∧ ClosedFrame t := by
  induction hr with
  | refl u =>
    intro s hs he
    exact ⟨s, .refl _, he, hs⟩
  | @step u v w huv _ ih =>
    intro s hs he
    have h := step_closed (env := env) (p := p) hs
    rw [he, h.1] at huv
    cases hstep : Clif.step env p s with
    | done vs m => rw [hstep] at huv; cases huv
    | trapped c => rw [hstep] at huv; cases huv
    | stuck m => rw [hstep] at huv; cases huv
    | next s' =>
      rw [hstep] at huv
      obtain ⟨t, ht, hfin, hclosed⟩ := ih s' (h.2 s' hstep) (Clif.StepResult.next.inj huv).symm
      exact ⟨t, .step hstep ht, hfin, hclosed⟩

/-- The existing runtime trap premise transports from the original entry. Every normalized
statement trap has the same source step; the checked leaf has no direct or indirect calls. -/
theorem trapsExplicit_of_check {f g : Clif.Function} (h : normalize? f = some g)
    {args : List Clif.Val} {cs : Clif.State} (he : ClifEntry f args cs)
    {env : Clif.Env} {p : Clif.Program} (ht : TrapsExplicit env p cs) :
    TrapsExplicit env p (withFunction cs g) := by
  obtain ⟨b, xs, hbs, hterm, hsafe⟩ := leaf_of_check h
  obtain ⟨b', he', hb, ht', -, -⟩ := he.entry
  have hentry : f.entry? = some b := by simp [Clif.Function.entry?, hbs]
  rw [hentry] at he'
  cases he'
  have hclosed : ClosedFrame cs := ⟨he.callers, hb ▸ hsafe, xs, ht'.trans hterm⟩
  have heq : withFunction cs g = withFunction cs (normalize cs.frame.func) := by
    rw [he.func, normalized_of_check h]
  have pull (s : Clif.State) (hr : Reach env p (withFunction cs g) s) :=
    reach_pullback hr cs hclosed heq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s c st rest hr htrap hbody
    obtain ⟨t, hreach, rfl, hclose⟩ := pull s hr
    rw [(step_closed hclose).1] at htrap
    have hsame : Clif.step env p t = .trapped c := by
      cases hstep : Clif.step env p t <;> rw [hstep] at htrap <;> first | exact htrap | cases htrap
    exact ht.stmt t c st rest hreach hsame hbody
  · intro s c fn vals et hr _ _ hty
    obtain ⟨t, -, rfl, hclose⟩ := pull s hr
    obtain ⟨ys, hy⟩ := hclose.2.2
    change t.frame.term = _ at hty
    rw [hy] at hty
    cases hty
  · intro s c callee vals et hr _ _ hty
    obtain ⟨t, -, rfl, hclose⟩ := pull s hr
    obtain ⟨ys, hy⟩ := hclose.2.2
    change t.frame.term = _ at hty
    rw [hy] at hty
    cases hty
  · intro s st rest sig callee vals hr hbody hi
    obtain ⟨t, -, rfl, hclose⟩ := pull s hr
    change t.frame.body = _ at hbody
    have hsafe := List.all_eq_true.mp hclose.2.1 st (hbody.symm ▸ List.mem_cons_self)
    rw [hi] at hsafe
    cases hsafe
  · intro s callee vals et hr _ hty
    obtain ⟨t, -, rfl, hclose⟩ := pull s hr
    obtain ⟨ys, hy⟩ := hclose.2.2
    change t.frame.term = _ at hty
    rw [hy] at hty
    cases hty

/-- A compiled normalized leaf that refines the normalized run also refines the original run.
The compiler theorem and all of its original scope and machine premises are unchanged. -/
theorem armRefines_of_check {f g : Clif.Function} (h : normalize? f = some g)
    {args : List Clif.Val} {cs : Clif.State} (he : ClifEntry f args cs)
    {env : Clif.Env} {p : Clif.Program} {fuel : Nat} {fb : FnBin} {base ra : BitVec 64}
    {astep : Arm.ArmState → Arm.ArmState} {s : Arm.ArmState}
    (hs : ArmRefines fb base ra astep s (Clif.runLoop env p fuel (withFunction cs g))) :
    ArmRefines fb base ra astep s (Clif.runLoop env p fuel cs) := by
  obtain ⟨b, hb, hbody, hterm, -, -⟩ := he.entry
  rw [runLoop_eq_of_check h env p fuel cs he.func ⟨b, hb, hbody, hterm⟩] at hs
  exact hs

end E2E.VmctxLeaf
