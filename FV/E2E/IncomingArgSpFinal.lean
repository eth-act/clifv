import FV.E2E.IncomingArgSpStraight
import FV.E2E.DeadCleanupWorld

/-!
# Checked legacy lowering to an SP-relative argument artifact (#959)

The optional producer replays the plain integer checked cleanup path with the supplied
allocation, checks the actual straight-line frame, and emits the rewritten assembly through
the ordinary binary encoder. Nothing in the ordinary producer calls it.
-/

namespace Backend.IncomingArgSp
open Backend.Proof Backend.Proof.Driver Backend.DeadCleanup E2E E2E.ExecFrame

/-- The compiler receipt ties both loaded images to the same lowering and allocation. -/
structure CheckedPatch where
  raw : VCode
  prepared : VCode
  af : AFunc
  legacyAsm : FnAsm
  legacyBin : FnBin
  asm : FnAsm
  bin : FnBin

private def require (ok : Bool) (why : String) : Except String Unit :=
  if ok then .ok () else .error why

private theorem require_eq_ok {ok : Bool} {why : String} {u : Unit}
    (h : require ok why = .ok u) : ok = true := by
  cases ok <;> simp_all [require]

/-- Optional compiler entry. The driver must use `asm`/`bin` from the successful receipt,
not apply a second rewrite to another result. An unchanged binary is not a selected patch. -/
def compileChecked (f : Clif.Function) (k : Nat) (rf : RFunc) : Except String CheckedPatch := do
  require (Backend.verifiable f) "incoming arguments: outside the legacy proved source subset"
  let vc ← lowerFunction f
  require (lowerCheck f vc) "incoming arguments: lowerCheck"
  let vcp ← prepareChecked (cleanupStage f vc)
  checkAlloc vcp rf
  let af ← lowerRFunc vcp rf
  let fa ← emitFunc k af
  require (formsCoveredB ⟨fa.k, af.slotBase⟩ vcp) "incoming arguments: unsupported register-level form"
  require (straightBody? af fa).isSome "incoming arguments: outside the checked straight-line frame"
  let fb ← fa.layout
  let (fa', fb') ← patchBinary af.slotBase af.frameSize fa
  require (fb'.words != fb.words) "incoming arguments: no rewritten word"
  return ⟨vc, vcp, af, fa, fb, fa', fb'⟩

/-- All compiler-side hypotheses of the proof are recovered from the successful result. -/
theorem compileChecked_spec {f : Clif.Function} {k : Nat} {rf : RFunc} {q : CheckedPatch}
    (h : compileChecked f k rf = .ok q) :
    Backend.verifiable f = true ∧
      CompiledCleanup f k q.raw q.prepared rf q.af q.legacyAsm q.legacyBin ∧
      FormsCovered ⟨q.legacyAsm.k, q.af.slotBase⟩ q.prepared ∧
      (∃ l b, straightBody? q.af q.legacyAsm = some (l, b)) ∧
      patchBinary q.af.slotBase q.af.frameSize q.legacyAsm = .ok (q.asm, q.bin) := by
  simp only [compileChecked, bind_eq_ok] at h
  obtain ⟨_, hs, vc, hl, _, hcheck, vcp, hp, u, hra, af, ha, fa, he, _, hf, _, ht,
    fb, hfb, ⟨fa', fb'⟩, hpatch, _, _, hq⟩ := h
  have hq' : CheckedPatch.mk vc vcp af fa fb fa' fb' = q := Except.ok.inj hq
  subst q
  have hL := require_eq_ok hcheck
  have hal := AllocAF.of_lowerRFunc ha
  have hc : CompiledCleanupAL f k vc vcp rf af fa fb false :=
    CompiledCleanupAL.of_prepareChecked hl hL (by
      rw [cleanupStageCheckedWith_true (fun _ => hL)]; exact hp)
      (allocChecked_of_checkAlloc (by cases u; exact hra)) hal (noLeaf_of_lowerRFunc ha) he hfb
  refine ⟨require_eq_ok hs, ⟨hl, hL, hc.prepare, hc.prepOk, by cases u; exact hra, ha, he, hfb⟩,
    (formsCoveredB_iff _ _).mp (require_eq_ok hf), ?_, hpatch⟩
  cases hS : straightBody? af fa with
  | none => have := require_eq_ok ht; simp [hS] at this
  | some p => exact ⟨p.1, p.2, rfl⟩

/-- Standard kept-memory world for one activation. `G` includes any bytes of the image that
may differ between the original and patched load; these are not source-program data. -/
abbrev world (q : CheckedPatch) (rf : RFunc) (K : Nat) (G : BitVec 64 → Prop)
    (s : Arm.ArmState) : BitVec 64 → Prop :=
  frameWG K (RAFrame.compute q.prepared rf).intBase (RAFrame.compute q.prepared rf).size q.af G s

/-- Source-to-Arm correctness for the actual optional compiler output. The legacy and patched
entry states agree on registers and on memory outside the kept region `G`. The usual ABI,
source memory and external-semantics contracts are load-time/run-time hypotheses, not compiler
admission conditions. The bytes run are precisely `q.bin`, produced by `compileChecked`. -/
theorem backend_correct_incoming_arg_sp {f : Clif.Function} {k : Nat} {rf : RFunc} {q : CheckedPatch}
    (h : compileChecked f k rf = .ok q)
    {p : Clif.Program} (hScope : ∀ n, p.func? n = none)
    {X : ExtSem} {H : ArmHooks} {syms : String → Option Nat} {env : Clif.Env}
    {K : Nat} {G : BitVec 64 → Prop} {base ra : BitVec 64} {s t w₀ : Arm.ArmState}
    (hent : AbiEntry q.legacyBin base ra s) (ht : AbiEntry q.bin base ra t) (hsim : SimR G s t)
    (hres : StackAvail K q.af s) (hbe : BodyEntry q.af s w₀)
    (hG : ∀ a, G a → ¬ StackBelow (frameDrop q.af + K) (spv s) a)
    (hC : CalleeOkG (world q rf K G s) K G s (CallAt q.legacyAsm base) X H q.prepared.CallSite
      (fun _ _ => False))
    (hCT : q.prepared.hasTryCall = true →
      CalleeTryOkG (world q rf K G s) K G s (CallAt q.legacyAsm base) X H q.prepared.TrySite
        (fun _ _ => False))
    (hTls : q.prepared.hasTls = true → TlsOk (world q rf K G s) K X H)
    (hX : XCallsOk env (f.externs.map (·.2))
      (RelW ⟨world q rf K G s, syms, q.af.slotBase, (RAFrame.compute q.prepared rf).intBase⟩ f (spv w₀)) X)
    (hXI : XCallsIndOk env (indSigs f)
      (RelW ⟨world q rf K G s, syms, q.af.slotBase, (RAFrame.compute q.prepared rf).intBase⟩ f (spv w₀)) X)
    (hsym : ∀ n a, syms n = some a → X.sym n 0 = BitVec.ofNat 64 a)
    {args : List Clif.Val} {cs : Clif.State}
    (hargs : ArgsIn f.sig args s) (havoid : StackArgsAvoid (world q rf K G s) f.sig args s)
    (hcs : ClifEntry f args cs)
    (hrel : RelW ⟨world q rf K G s, syms, q.af.slotBase, (RAFrame.compute q.prepared rf).intBase⟩ f
      (spv w₀) cs.frame.slots cs.mem w₀)
    (htr : TrapsExplicit env p cs) (fuel : Nat) :
    ArmRefines q.bin base ra (ArmStepX X H q.asm) t (Clif.runLoop env p fuel cs) := by
  obtain ⟨hSource, hc, hCov, ⟨l, b, hStraight⟩, hPatch⟩ := compileChecked_spec h
  have hSub := InSubset.of_verifiable hSource hScope
  obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets hc.layout
  obtain ⟨plan, hplan, _, hk⟩ := emitFunc_ok hc.emit
  let R : RL := ⟨q.prepared, rf, q.af, q.legacyAsm, q.legacyBin, lm, base, s, X, H, plan.ps,
    K, G, fun _ _ => False⟩
  have hR : R.Wf := ⟨allocChecked_of_checkAlloc hc.check, AllocAF.of_lowerRFunc hc.alloc,
    by change emitFunc q.legacyAsm.k q.af = _; rw [hk]; exact hc.emit,
    hc.layout, hlm, by change 4 * q.legacyBin.words.size ≤ _; have := hent.fits; omega,
    hres, ⟨plan, by change emitPlan q.legacyAsm.k q.af = _; rw [hk]; exact hplan, rfl⟩,
    hent.program, hG,
    noLeaf_of_lowerRFunc hc.alloc⟩
  have hBody : BodyEntryW R.F R.vc.EntryArg R.af s w₀ :=
    hbe.w _ fun r ⟨_, _, hvb, hi, _, hv⟩ =>
      ((ctlCheck_args hR.alloc.ok.2.2 hvb hi).2.2 _ hv).2
  have hAt : ArgsAtEntry R.F f.sig args w₀ :=
    argsAtEntry_bodyL (noLeaf_of_lowerRFunc hc.alloc) (entryRegs_of_check hc.lowerOk) hbe hargs havoid hres
  obtain ⟨ρ₀, hRun, hTrap⟩ := regLevel_straight hR hent hStraight hCov hC hCT hTls hBody
    hPatch ht.program hsim (fun _ h => h)
  let sem := valueSem R.F R.ctx X
  have hSem : R.valueSem = sem := by
    funext i us w
    simp [RL.valueSem, valueSemV, sem, valueSem, R, csemV_bot]
  rw [hSem] at hRun hTrap
  have hI := iselSim_relW_cleanup_stage hSub hc hX hXI hsym rfl ρ₀ hcs hrel hAt htr fuel
  obtain ⟨prRet, prTrap⟩ := prune_correct (vc := skipStage f q.raw)
    (fun _ _ _ _ _ _ hp he => valueSem_pure hp he) (valueSem_cmpOverwrite R.F R.ctx X) ρ₀ w₀
  obtain ⟨prepRet, prepTrap⟩ := prepareCorrect_of_check (driverSem_valueSem R.F R.ctx X) hc.prepOk ρ₀ w₀
  cases hr : Clif.runLoop env p fuel cs with
  | returned vals cm =>
    obtain ⟨us, outs, w, hv, hus, hlen, hhold, hmem⟩ := hI.1 vals cm hr
    obtain ⟨n, hret, hregs, hmemF⟩ := hRun us outs w (prepRet _ _ _ (prRet _ _ _ hv))
    refine ⟨n, hret, ?_, memAgree_of hmem hmemF⟩
    intro j v hj
    have hjv : j < vals.length := (List.getElem?_eq_some_iff.mp hj).1
    have hju : j < us.length := by have := hhold.1; omega
    obtain ⟨x, hx⟩ : ∃ x, outs[j]? = some x :=
      ⟨outs[j]'(by have := hhold.1; omega), List.getElem?_eq_getElem _⟩
    have hp : (us[j]'hju).2 = Reg.x j := hus.x hjv hju
    have hr := hregs j (us[j]'hju).1 (us[j]'hju).2 x (by simp [List.getElem?_eq_getElem hju]) hx
    rw [hp, regVal_x] at hr
    show VHolds v (ofX (xreg j (runX (ArmStepX X H q.asm) n t)))
    rw [hr]
    exact hhold.2 j v x hj hx
  | trapped c => exact (hTrap c (prepTrap _ (prTrap _ (hI.2 c hr)))).elim
  | stuck _ => trivial
  | outOfFuel => trivial

end Backend.IncomingArgSp
