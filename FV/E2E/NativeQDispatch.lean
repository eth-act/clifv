import FV.E2E.NativeQCover
import FV.E2E.RegLevelValueGS
import FV.E2E.GuardedQSelect
import FV.E2E.RegLevelLeafKeep

namespace Backend.Proof

private theorem withQMem_other {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {i : MInst} (hl : ∀ d am fl, i ≠ .load .fpuLoad128 (.vreg d .float) am fl)
    (hs : ∀ d am fl, i ≠ .store .fpuStore128 (.vreg d .float) am fl)
    (us : List CV) (w : Arm.ArmState) : E2E.withQMem F Rd ctx base i us w = base i us w := by
  unfold E2E.withQMem
  split
  · exact False.elim (hl _ _ _ rfl)
  · exact False.elim (hs _ _ _ rfl)
  · exact False.elim (hs _ _ _ rfl)
  · rfl

private theorem MStep.resem {vc : VCode} {rf : RFunc} {sem sem' : Sem}
    {c c' : MConf CV Arm.ArmState} (h : MStep vc sem ckeep rf c c')
    (he : ∀ b k allocs its m w vb i, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
      vc.blocks[b]? = some vb → vb.insts[k]? = some i → ∀ us, sem i us w = sem' i us w) :
    MStep vc sem' ckeep rf c c' := by
  cases h with
  | move => exact .move
  | op hb hi hop hsz hs hl hho hcl hn =>
    rw [he _ _ _ _ _ _ _ _ rfl hb hi] at hs
    exact .op hb hi hop hsz hs hl hho hcl hn

private theorem withQSelect_sem (R : RL) : E2E.withQSelect R.sem = R.sem := by
  funext i us w
  cases i
  all_goals try rfl
  case vecCSel d n m c =>
    change qSelectSem (.vecCSel d n m c) us w = csem R.F R.ctx R.X (.vecCSel d n m c) us w
    rw [csem_qSelect]
    rcases us with _ | ⟨a, _ | ⟨b, _ | ⟨x, xs⟩⟩⟩ <;> rfl

/-- An allocated step in the receipt model can be used by the guarded machine
simulation. The scalar read guard is required on the actual operands only
when the Q-memory wrapper delegates to the base semantics. -/
theorem nativeReceipt_step_guarded {R : RL} {Y : BitVec 64 → Prop}
    {Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop} {c c' : MConf CV Arm.ArmState}
    (h : MStep R.vc (E2E.nativeQSem R.F (fun x => ¬ Y x) R.ctx R.sem) ckeep R.rf c c')
    (hg : ∀ b k allocs its m w vb i ops, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
      R.vc.blocks[b]? = some vb → vb.insts[k]? = some i → i.operands = .ok ops →
      (∀ d am fl, i ≠ .load .fpuLoad128 (.vreg d .float) am fl) →
      (∀ d am fl, i ≠ .store .fpuStore128 (.vreg d .float) am fl) →
      WGuardS R.F R.ctx R.X Ok i (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w) :
    MStep R.vc (E2E.withQMem R.F (fun x => ¬ Y x) R.ctx (R.semGS Ok)) ckeep R.rf c c' := by
  cases h with
  | move => exact .move
  | @op b k allocs its m w vb i ops outs outs' w' ctl m2 c' hb hi hop hsz hs hl hho hcl hn =>
    refine .op hb hi hop hsz ?_ hl hho hcl hn
    simp only [E2E.nativeQSem, withQSelect_sem] at hs
    by_cases hl' : ∃ d am fl, i = .load .fpuLoad128 (.vreg d .float) am fl
    · obtain ⟨d, am, fl, rfl⟩ := hl'
      exact hs
    by_cases hs' : ∃ d am fl, i = .store .fpuStore128 (.vreg d .float) am fl
    · obtain ⟨d, am, fl, rfl⟩ := hs'
      generalize List.map (m ·.2) ((ops.zip allocs).toList.filter (·.1.isUse)) = us at hs ⊢
      cases us <;> exact hs
    have hnl : ∀ d am fl, i ≠ .load .fpuLoad128 (.vreg d .float) am fl :=
      fun d am fl he => hl' ⟨d, am, fl, he⟩
    have hns : ∀ d am fl, i ≠ .store .fpuStore128 (.vreg d .float) am fl :=
      fun d am fl he => hs' ⟨d, am, fl, he⟩
    rw [withQMem_other hnl hns] at hs ⊢
    have hguard := hg b k allocs its m w vb i ops rfl hb hi hop hnl hns
    unfold RL.sem at hs
    unfold RL.semGS csemVGS
    split
    · exact hs
    · contradiction

/-- When the guard accepts the frame footprint, it does not exclude any
successful base step. The native memory wrapper still checks its own `Y`
footprint; this equation does not establish `Ok w Y` for its reads. -/
theorem nativeReceipt_sem_eq_of_frame {R : RL} {Rd : BitVec 64 → Prop}
    {Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop} (hOk : ∀ w, Ok w R.F) :
    E2E.nativeQSem R.F Rd R.ctx R.sem = E2E.withQMem R.F Rd R.ctx (R.semGS Ok) := by
  have hsem : R.semGS Ok = R.sem := by
    funext i us w
    unfold RL.semGS csemVGS RL.sem
    split
    · rfl
    · rename_i hn
      cases hs : csemV R.gv R.F R.ctx R.X i us w with
      | none => rfl
      | some r =>
        exact False.elim (hn ⟨R.F, fun _ hf => hf, hOk w,
          fun _ => .inl ⟨r, csemV_sub hs⟩⟩)
  rw [hsem, E2E.nativeQSem, withQSelect_sem]

/-- Preserve the complete allocated receipt trace when the read guard holds
at each reachable instruction. Endpoints, including return values and the
outgoing world, are unchanged. -/
theorem nativeReceipt_star_guarded {R : RL} {Y : BitVec 64 → Prop}
    {Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop} {start finish : MConf CV Arm.ArmState}
    (h : Star (MStep R.vc (E2E.nativeQSem R.F (fun x => ¬ Y x) R.ctx R.sem) ckeep R.rf)
      start finish)
    (hg : ∀ c, Star (MStep R.vc (E2E.nativeQSem R.F (fun x => ¬ Y x) R.ctx R.sem) ckeep R.rf)
      start c → ∀ b k allocs its m w vb i ops, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
      R.vc.blocks[b]? = some vb → vb.insts[k]? = some i → i.operands = .ok ops →
      (∀ d am fl, i ≠ .load .fpuLoad128 (.vreg d .float) am fl) →
      (∀ d am fl, i ≠ .store .fpuStore128 (.vreg d .float) am fl) →
      WGuardS R.F R.ctx R.X Ok i (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w) :
    Star (MStep R.vc (E2E.withQMem R.F (fun x => ¬ Y x) R.ctx (R.semGS Ok)) ckeep R.rf)
      start finish := by
  induction h with
  | refl c => exact .refl c
  | @step a b c hab _ ih =>
    refine .step (nativeReceipt_step_guarded hab (hg a (.refl a))) ?_
    exact ih (fun x hx => hg x (.step hab hx))

private theorem legacy_not_qMem {ctx : FnCtx} {i : MInst}
    (h : i.isCtl = true ∨ FormOk ctx i = true ∨ i.isPoolLoad = true ∨ IsQSelectForm i) :
    (∀ d am fl, i ≠ .load .fpuLoad128 (.vreg d .float) am fl) ∧
      (∀ d am fl, i ≠ .store .fpuStore128 (.vreg d .float) am fl) := by
  constructor <;> rintro d am fl rfl <;> simp [MInst.isCtl, FormOk, MInst.isPoolLoad, IsQSelectForm] at h

/-- Operations without havoc or clobbers have an exact allocated successor,
including branches and ABI return transitions. -/
theorem mstep_op_det_of_noHavoc {R : RL} {sem : Sem}
    {b k : Nat} {a : Array Loc} {its : List RItem} {m : Loc → CV} {w : Arm.ArmState}
    {vb : VBlock} {i : MInst} {c₁ c₂ : MConf CV Arm.ArmState}
    (hb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i)
    (hh : ∀ ctl, havocFrom i ctl = none) (hc : i.clobbers = [])
    (h₁ : MStep R.vc sem ckeep R.rf (.run ⟨b, .op k a :: its, m, w⟩) c₁)
    (h₂ : MStep R.vc sem ckeep R.rf (.run ⟨b, .op k a :: its, m, w⟩) c₂) :
    c₁ = c₂ := by
  cases h₁ with
  | op hb₁ hi₁ hop₁ _ hs₁ _ ho₁ hc₁ hn₁ =>
    rw [hb] at hb₁; cases hb₁
    rw [hi] at hi₁; cases hi₁
    cases h₂ with
    | op hb₂ hi₂ hop₂ _ hs₂ _ ho₂ hc₂ hn₂ =>
      rw [hb] at hb₂; cases hb₂
      rw [hi] at hi₂; cases hi₂
      rw [hop₁] at hop₂; cases hop₂
      rw [hs₁] at hs₂; cases hs₂
      obtain rfl := ho₁.2.1 (hh _)
      obtain rfl := ho₂.2.1 (hh _)
      rw [hc] at hc₁ hc₂
      have he := funext fun l => (hc₁.1 l (by simp)).trans (hc₂.1 l (by simp)).symm
      subst_vars
      cases hn₁ with
      | goto _ hsucc₁ hitems₁ =>
        cases hn₂ with
        | goto _ hsucc₂ hitems₂ =>
          rw [hsucc₁] at hsucc₂; cases hsucc₂
          rw [hitems₁] at hitems₂; cases hitems₂
          rfl
      | next => cases hn₂; rfl
      | ret => cases hn₂; rfl
      | halt => cases hn₂; rfl

/-- Q memory never havocs an allocated output or clobbers a register. -/
theorem qMemMStep_det {R : RL} {Fn Rd : BitVec 64 → Prop} {base : Sem}
    {b k : Nat} {a : Array Loc} {its : List RItem} {m : Loc → CV} {w : Arm.ArmState}
    {vb : VBlock} {i : MInst} {c₁ c₂ : MConf CV Arm.ArmState}
    (hb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i)
    (hm : IsQMemForm i)
    (h₁ : MStep R.vc (E2E.withQMem Fn Rd R.ctx base) ckeep R.rf (.run ⟨b, .op k a :: its, m, w⟩) c₁)
    (h₂ : MStep R.vc (E2E.withQMem Fn Rd R.ctx base) ckeep R.rf (.run ⟨b, .op k a :: its, m, w⟩) c₂) :
    c₁ = c₂ := by
  apply mstep_op_det_of_noHavoc hb hi _ _ h₁ h₂
  · intro ctl
    obtain ⟨_, _, _, _, rfl | rfl⟩ := hm <;> cases ctl <;> rfl
  · obtain ⟨_, _, _, _, rfl | rfl⟩ := hm <;> rfl

/-- Exact realization of the allocated successor at a checked Q-memory
instruction. In particular the outgoing world can be used by the next
source-corresponding allocated step without a shape-only substitution. -/
theorem realizes_qMem_exact {R : RL} (hR : R.Wf)
    {Y : BitVec 64 → Prop} {base : Sem} {s : Arm.ArmState} {j : Nat}
    {ps : PState} {T : List Line} {b k : Nat} {a : Array Loc} {its : List RItem}
    {m : Loc → CV} {w : Arm.ArmState} {vb : VBlock} {i : MInst}
    {c' : MConf CV Arm.ArmState}
    (hq : QW R s j ps T (.run ⟨b, .op k a :: its, m, w⟩))
    (hb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i) (hm : IsQMemForm i)
    (hG : MStep R.vc (E2E.withQMem R.F (fun x => ¬ Y x) R.ctx base) ckeep R.rf
      (.run ⟨b, .op k a :: its, m, w⟩) c') :
    ∃ n, R.SegNA Y s j ps T (.run ⟨b, .op k a :: its, m, w⟩) c' n ∧ R.FRFree s n := by
  have hm₀ := hm
  obtain ⟨d, am, fl, _, hform⟩ := hm
  have hsr := q_stRel hq.q
  have herr : Arm.r .ERR w = .None := by
    rw [← hsr.world.1 .ERR (by simp [Masked]), hsr.err]
  have hstep := hG
  cases hG with
  | op hb' hi' hop hsz hs hlen _ _ hn =>
    rw [hb] at hb'; cases hb'
    rw [hi] at hi'; cases hi'
    obtain ⟨_, _, _, rfl⟩ := withQMem_result hform herr hs
    cases hn with
    | next hk =>
      obtain ⟨n, d, hreal, hseg, hf⟩ := realizes_guardedQMemNAF hR hq hb hi hform hop hsz hs hlen hk
      have he := qMemMStep_det hb hi hm₀ hreal hstep
      cases he
      exact ⟨n, hseg, hf⟩

/-- Counted dispatch for checked native movement, using the scalar/select
step unchanged on instructions outside guarded Q memory. -/
theorem realizes_stepNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc)
    {s : Arm.ArmState} {j : Nat} {ps : PState} {T : List Line} {c c' : MConf CV Arm.ArmState}
    (hq : QW R s j ps T c) (hA : AInv R c) (hP : P s)
    (hG : MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf c c')
    (hguard : ∀ b k allocs its m w vb i, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
      R.vc.blocks[b]? = some vb → vb.insts[k]? = some i → IsQMemForm i → Ok w Y)
    (hns : ∀ b src dst its m w, c = .run ⟨b, .move src dst :: its, m, w⟩ → src.isSave = false) :
    ∃ n c'', MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf c c'' ∧
      MConf.ShapeEq c'' c' ∧ AInv R c'' ∧ R.QWn j ps T c c'' (iterN R.step n s) ∧
      (∀ i < n, R.GoodX (iterN R.step i s) ∧ R.WReadsIn Ok (iterN R.step i s)) ∧
      countIn R.CallSt R.step s n = opCalls R.vc c ∧ R.SegLenA j ps T c c'' s n ∧ R.FRFree s n := by
  by_cases legacy : ∀ b k allocs its m w vb i, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
    R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
    i.isCtl = true ∨ FormOk R.ctx i = true ∨ i.isPoolLoad = true ∨ IsQSelectForm i
  · have he : ∀ b k allocs its m w vb i, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i → ∀ us,
        E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok) i us w = R.semGS Ok i us w := by
      intro b k allocs its m w vb i hc hb hi us
      have hn := legacy_not_qMem (legacy b k allocs its m w vb i hc hb hi)
      exact withQMem_other hn.1 hn.2 us w
    have hold := hG.resem he
    obtain ⟨n, c'', hm, hsh, hA', hq', ht, hcnt, hl, hf⟩ :=
      realizes_stepCWSFQSelect hR Ok hC hT hTls legacy hq hA hP hold hns
    exact ⟨n, c'', hm.resem (fun b k a t m w vb i hc hb hi us => (he b k a t m w vb i hc hb hi us).symm),
      hsh, hA', hq', ht, hcnt, hl, hf⟩
  · cases hG with
    | move => exact False.elim (legacy (by intro _ _ _ _ _ _ _ _ h; cases h))
    | @op b k allocs its m w vb i ops outs outs' w' ctl m2 c' hb hi hop hsz hs hlen hho hcl hn =>
      have hmem : IsQMemForm i := by
        have hn : ¬ (i.isCtl = true ∨ FormOk R.ctx i = true ∨ i.isPoolLoad = true ∨ IsQSelectForm i) := by
          intro h
          apply legacy
          intro b' k' a' t' m' w' vb' i' hc hb' hi'
          cases hc
          rw [hb] at hb'; cases hb'
          rw [hi] at hi'; cases hi'
          exact h
        rcases hcov b vb k i hb hi with hc | hf | hp | hqsel | hm
        · exact (hn (.inl hc)).elim
        · exact (hn (.inr (.inl hf))).elim
        · exact (hn (.inr (.inr (.inl hp)))).elim
        · exact (hn (.inr (.inr (.inr hqsel)))).elim
        · exact hm
      have hOk := hguard b k allocs its m w vb i rfl hb hi hmem
      have hstep := MStep.op hb hi hop hsz hs hlen hho hcl hn
      obtain ⟨n, ⟨hq', hgood, hlen'⟩, hf⟩ := realizes_qMem_exact hR hq hb hi hmem hstep
      obtain ⟨d, am, fl, _, hform⟩ := hmem
      have hsr := q_stRel hq.q
      have herr : Arm.r .ERR w = .None := by
        rw [← hsr.world.1 .ERR (by simp [Masked]), hsr.err]
      obtain ⟨_, _, _, rfl⟩ := withQMem_result hform herr hs
      cases hn with
      | next hk =>
        have hop0 : opCalls R.vc (.run ⟨b, .op k allocs :: its, m, w⟩) = 0 := by
          rcases hform with rfl | rfl <;> simp [opCalls, hb, hi, MInst.isCallI]
        exact ⟨n, _, hstep, MConf.shapeEq_rfl _, aInv_step_anySem hR hq.q hA hstep, hq',
          (fun a ha => ⟨(hgood a ha).1.1, Y, hYF, .inr ⟨w, hOk⟩, (hgood a ha).2⟩),
          hop0.symm ▸ countIn_zero_of (fun a ha => (hgood a ha).1.2),
          RL.segLenA_of_run ⟨_, rfl⟩ hlen', hf⟩

/-- The counted allocation simulation for scalar code mixed with checked
native Q loads, stores, and selects. -/
theorem realizes_allNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc)
    {s : Arm.ArmState} {j : Nat} {ps : PState} {T : List Line} {c c' : MConf CV Arm.ArmState}
    (hq : QWA R s j ps T c) (hP : P s)
    (hG : MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf c c')
    (hguard : ∀ b k allocs its m w vb i, c = .run ⟨b, .op k allocs :: its, m, w⟩ →
      R.vc.blocks[b]? = some vb → vb.insts[k]? = some i → IsQMemForm i → Ok w Y) :
    ∃ n c'', MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf c c'' ∧
      MConf.ShapeEq c'' c' ∧
      QWA R (iterN R.step n s) (R.nextW j ps T c c'' (Arm.r .PC (iterN R.step n s))).1
        (R.nextW j ps T c c'' (Arm.r .PC (iterN R.step n s))).2.1
        (R.nextW j ps T c c'' (Arm.r .PC (iterN R.step n s))).2.2 c'' ∧
      (∀ i < n, R.GoodX (iterN R.step i s) ∧ R.WReadsIn Ok (iterN R.step i s)) ∧
      countIn R.CallSt R.step s n = opCalls R.vc c ∧ R.SegLenA j ps T c c'' s n ∧ R.FRFree s n := by
  refine realizesQWA (Tr := fun u => R.GoodX u ∧ R.WReadsIn Ok u) (Ex := R.FRFree) hR
    (fun s => RL.frFree_zero R s) ?_ ?_
    (fun hq hA hns => realizes_stepNativeQ hR Ok hYF hC hT hTls hcov hq hA hP hG hguard hns) hq hG
  · intro b k a its m w c' vb us hb hi h
    apply rets_mstepGS hb hi
    apply h.resem
    intro b' k' a' t' m' w' vb' i' he hb' hi' vals
    cases he
    rw [hb] at hb'; cases hb'
    rw [hi] at hi'; cases hi'
    rfl
  · intro s j ps T b src dst its m w hq hs
    obtain ⟨n, h1, h2, h3, h4⟩ := realizes_moveNAF (Y := fun _ => True) hR hq hs
    exact ⟨n, h1, fun i hi => ⟨(h2 i hi).1.1, fun _ => True, fun _ _ => trivial,
      .inl fun _ => trivial, (h2 i hi).2⟩, countIn_zero_of fun i hi => (h2 i hi).1.2, h3, h4⟩

/-- Use the allocated successor selected by the machine simulation, rather
than requiring it to make the same choices for clobbered values as a
separately constructed allocation trace. -/
theorem realizes_nativeQ_forward {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a) (hPstep : ∀ s, P s → P (R.step s))
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc)
    (hguard : ∀ w, Ok w Y) :
    Realizes R.vc R.rf (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.step
      (fun s c => P s ∧ ∃ j ps T, QWA R s j ps T c) R.GoodX := by
  intro s c c' h hs
  obtain ⟨hp, j, ps, T, hq⟩ := h
  obtain ⟨n, d, hstep, _, hq', ht, _, _, _⟩ :=
    realizes_allNativeQ hR Ok hYF hC hT hTls hcov hq hp hs
      (fun _ _ _ _ _ w _ _ _ _ _ _ => hguard w)
  have hpN : ∀ k, P (iterN R.step k s) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
      rw [iterN_add]
      exact hPstep _ ih
  exact ⟨n, d, hstep, ⟨hpN n, _, _, _, hq'⟩, fun i hi => (ht i hi).1⟩

/-- Advance through the VCode prefix using the checker relation, and stop
before the final allocated return instruction so the epilogue can run. -/
theorem nativeQ_forward_before_return {R : RL} {P : Arm.ArmState → Prop}
    {sem : ISem CV Arm.ArmState} {rel : MConf CV Arm.ArmState → VConf CV Arm.ArmState → Prop}
    (hSim : IsSimulation R.vc R.rf sem ckeep rel)
    (hReal : Realizes R.vc R.rf sem ckeep R.step
      (fun s c => P s ∧ ∃ j ps T, QWA R s j ps T c) R.GoodX)
    {v : VConf CV Arm.ArmState} {last : VState CV Arm.ArmState}
    {vals : List CV} {w s : Arm.ArmState} {c : MConf CV Arm.ArmState}
    (hprefix : Star (VStep R.vc sem) v (.run last))
    (finish : VStep R.vc sem (.run last) (.ret vals w))
    (hrel : rel c v) (hp : P s) {j : Nat} {ps : PState} {T : List Line}
    (hq : QWA R s j ps T c) :
    ∃ n before after, let t := iterN R.step n s
      (∀ i < n, R.GoodX (iterN R.step i s)) ∧ P t ∧
      (∃ j ps T, QWA R t j ps T before) ∧ rel before (.run last) ∧
      MStep R.vc sem ckeep R.rf before after ∧ rel after (.ret vals w) := by
  obtain ⟨a, mid, hmid, hrmid, ha⟩ :=
    forward hSim hReal hprefix hrel ⟨hp, j, ps, T, hq⟩
  obtain ⟨b, before, after, ⟨hp', hq'⟩, hr, hs, hr', hb⟩ :=
    forward_last hSim hReal finish mid.measure mid _ (Nat.le_refl _) hrmid hmid
  refine ⟨a + b, before, after, trace_add ha hb, ?_⟩
  rw [iterN_add]
  exact ⟨hp', hq', hr, hs, hr'⟩

/-- Compose counted machine segments along a guarded allocation trace. The
no-havoc and no-clobber conditions preserve the supplied trace's exact
successor, rather than replacing it with a shape-equivalent configuration. -/
theorem realizes_runNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc) (hPstep : ∀ s, P s → P (R.step s))
    {start finish : MConf CV Arm.ArmState}
    (run : Star (MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok))
      ckeep R.rf) start finish)
    (hops : ∀ c, Star (MStep R.vc (E2E.withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok))
      ckeep R.rf) start c →
      ∀ b k a its m w vb i, c = .run ⟨b, .op k a :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
        (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [] ∧ (IsQMemForm i → Ok w Y))
    {s : Arm.ArmState} {j : Nat} {ps : PState} {T : List Line}
    (hq : QWA R s j ps T start) (hp : P s) :
    ∃ n j' ps' T', QWA R (iterN R.step n s) j' ps' T' finish ∧
      (∀ i < n, R.GoodX (iterN R.step i s) ∧ R.WReadsIn Ok (iterN R.step i s)) := by
  have hpN : ∀ n u, P u → P (iterN R.step n u) := by
    intro n u hu
    induction n generalizing u with
    | zero => exact hu
    | succ n ih => exact ih _ (hPstep _ hu)
  induction run generalizing s j ps T with
  | refl c =>
    exact ⟨0, j, ps, T, hq, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | @step a b c hab _ ih =>
    have hhere := hops a (.refl a)
    obtain ⟨n, d, hd, _, hq', ht, _, _, _⟩ :=
      realizes_allNativeQ hR Ok hYF hC hT hTls hcov hq hp hab
        (fun b k a its m w vb i he hb hi => (hhere b k a its m w vb i he hb hi).2.2)
    have he : d = b := by
      cases hab with
      | move => cases hd; rfl
      | @op b k a its m w vb i ops outs outs' w' ctl m2 c' hb hi hop hsz hs hl hho hcl hn =>
        have hdet := hhere b k a its m w vb i rfl hb hi
        exact mstep_op_det_of_noHavoc hb hi hdet.1 hdet.2.1 hd
          (.op hb hi hop hsz hs hl hho hcl hn)
    subst d
    obtain ⟨m, j', ps', T', hfinal, ht'⟩ :=
      ih (fun x hx => hops x (.step hab hx)) hq' (hpN n s hp)
    exact ⟨n + m, j', ps', T', by simpa only [iterN_add] using hfinal,
      trace_add (T := fun u => R.GoodX u ∧ R.WReadsIn Ok u) ht ht'⟩

/-- Combine explicit epilogue restores with the allocator's return tokens
for untouched save slots. Only ABI-promised SIMD bits are compared. -/
theorem native_return_saved_slots {s t : Arm.ArmState} {saves : List Reg} {m : Loc → CV}
    (hrestore : ∀ r ∈ saves, slotVal t r = slotVal s r)
    (hregs : ∀ r, r.allocatable = true → r ∉ saves → regVal t r = m (.reg r))
    (hkeep : ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal s r)) :
    ∀ r ∈ calleeSaved, slotVal t r = slotVal s r := by
  intro r hr
  by_cases hsv : r ∈ saves
  · exact hrestore r hsv
  rcases calleeSaved_cases hr with ⟨j, rfl, hj₁, hj₂⟩ | ⟨j, rfl, hj₁, hj₂⟩
  · have h := hkeep (.x j) hr
    rw [← hregs (.x j) (calleeSaved_x hj₁ (by omega)).2 hsv] at h
    exact setWidth128_inj h
  · have h := hkeep (.v j) hr
    rw [← hregs (.v j) (calleeSaved_v hj₁ hj₂).2 hsv] at h
    exact setWidth128_inj h

open E2E in
/-- Execute the concrete epilogue from the last allocated return item.
The values observed at the ABI pins are those of the actual guarded
allocation step, including the full SIMD register value. -/
theorem realizes_returnNativeQ {R : RL} (hR : R.Wf) {Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop}
    {Rd : BitVec 64 → Prop} {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0)
    {s w w' : Arm.ArmState} {b k j : Nat} {a : Array Loc} {its : List RItem}
    {ps : PState} {T : List Line} {m m' : Loc → CV} {vals : List CV}
    {vb : VBlock} {pins : List (Reg × Reg)}
    (hq : QWA R s j ps T (.run ⟨b, .op k a :: its, m, w⟩))
    (hb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some (.rets pins))
    (hret : MStep R.vc (E2E.withQMem R.F Rd R.ctx (R.semGS Ok)) ckeep R.rf
      (.run ⟨b, .op k a :: its, m, w⟩) (.ret vals m' w'))
    (hkeep : ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r))
    (hLeaf : R.af.frame = false → xreg 29 s = xreg 29 R.s0 ∧ xreg 30 s = xreg 30 R.s0) :
    ∃ n, let t := iterN R.step n s
      (∀ i < n, R.GoodX (iterN R.step i s)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧
      xreg 29 t = xreg 29 R.s0 ∧ t.mem = s.mem ∧ t.program = s.program ∧
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field s) ∧
      ∀ (i : Nat) v p x, pins[i]? = some (v, p) → vals[i]? = some x → regVal t p = x := by
  cases hret with
  | op hb' hi' hop hsz hs hl hho hcl hn =>
    rw [hb] at hb'; cases hb'
    rw [hi] at hi'; cases hi'
    cases hn
    obtain ⟨n, ht, hpc, herr, hsp, hfp, hregs, hsave, hmem, hfield, hprog, hvals⟩ :=
      ret_machine hR hent hq.qa hb hi hLeaf
    exact ⟨n, ht, hpc, herr, hsp, hfp, hmem, hprog,
      native_return_saved_slots hsave hregs hkeep, hfield, hvals _ hop⟩

open E2E in
/-- Run a guarded allocated prefix and its final return to the concrete ABI
boundary. The memory conclusion concerns the allocated return world outside
the frame, while the pin conclusion is an equality of full register values. -/
theorem realizes_run_returnNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc) (hPstep : ∀ s, P s → P (R.step s))
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0)
    {start : MConf CV Arm.ArmState} {s w w' : Arm.ArmState} {b k j : Nat}
    {a : Array Loc} {its : List RItem} {ps : PState} {T : List Line}
    {m m' : Loc → CV} {vals : List CV} {vb : VBlock} {pins : List (Reg × Reg)}
    (run : Star (MStep R.vc (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf)
      start (.run ⟨b, .op k a :: its, m, w⟩))
    (hops : ∀ c, Star (MStep R.vc (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok))
      ckeep R.rf) start c →
      ∀ b k a its m w vb i, c = .run ⟨b, .op k a :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
        (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [] ∧ (IsQMemForm i → Ok w Y))
    (hq : QWA R s j ps T start) (hp : P s)
    (hLeaf : R.af.frame = false → xreg 29 s = xreg 29 R.s0 ∧ xreg 30 s = xreg 30 R.s0)
    (hb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some (.rets pins))
    (hkeep : ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r))
    (hret : MStep R.vc (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.rf
      (.run ⟨b, .op k a :: its, m, w⟩) (.ret vals m' w')) :
    ∃ n, let t := iterN R.step n s
      (∀ i < n, R.GoodX (iterN R.step i s)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧ xreg 29 t = xreg 29 R.s0 ∧
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = w.mem addr) ∧ t.program = w.program ∧
      w.program = R.fb.program R.base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field w) ∧
      (∀ addr, R.G addr → t.mem addr = R.s0.mem addr) ∧
      ∀ (i : Nat) v p x, pins[i]? = some (v, p) → vals[i]? = some x → regVal t p = x := by
  obtain ⟨n, j', ps', T', hq', ht⟩ :=
    realizes_runNativeQ hR Ok hYF hC hT hTls hcov hPstep run hops hq hp
  have hg := fun i hi => (ht i hi).1
  have hleaf : R.af.frame = false →
      xreg 29 (iterN R.step n s) = xreg 29 R.s0 ∧ xreg 30 (iterN R.step n s) = xreg 30 R.s0 := fun hf =>
    let h := RL.leafRegs hR hg hf
    ⟨h.1.trans (hLeaf hf).1, h.2.trans (hLeaf hf).2⟩
  obtain ⟨nr, htr, hpc, herr, hsp, hfp, hmem, hprog, hsave, hfield, hvals⟩ :=
    realizes_returnNativeQ hR hent hq' hb hi hret hkeep hleaf
  obtain ⟨_, hq''⟩ := qa_q hq'.qa
  have hw := (q_stRel hq'').world
  refine ⟨n + nr, trace_add (T := R.GoodX) hg htr, ?_⟩
  rw [iterN_add]
  exact ⟨hpc, herr, hsp, hfp, hsave, fun addr ha => by rw [hmem]; exact hw.2.1 addr ha,
    hprog.trans hw.2.2, hw.2.2.symm.trans (q_stRel hq'').prog,
    fun field hf h29 h31 => (hfield field hf h29 h31).trans (hw.1 field hf),
    fun addr ha => by rw [hmem]; exact (q_stRel hq'').gkeep addr ha, hvals⟩

private theorem native_star_last {α : Type} {r : α → α → Prop} {a c : α}
    (h : Star r a c) (hne : a ≠ c) : ∃ b, Star r a b ∧ r b c := by
  induction h with
  | refl => exact (hne rfl).elim
  | @step a b c hab _ ih =>
    by_cases he : b = c
    · cases he
      exact ⟨a, .refl a, hab⟩
    · obtain ⟨d, hd, hdc⟩ := ih he
      exact ⟨d, .step hab hd, hdc⟩

/-- Invert the terminal allocated return independently of the prefix. -/
theorem nativeReceipt_return_step {R : RL} (hR : R.Wf) {Rd : BitVec 64 → Prop}
    {start : MConf CV Arm.ArmState} {vals : List CV} {m' : Loc → CV} {w' : Arm.ArmState}
    (hlast : MStep R.vc (E2E.nativeQSem R.F Rd R.ctx R.sem) ckeep R.rf
      start (.ret vals m' w')) :
    ∃ b k a its vb pins,
      start = .run ⟨b, .op k a :: its, m', w'⟩ ∧
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧
      pins.length = vals.length := by
  cases hlast with
  | @op b k a its m w vb i ops outs outs' ww ctl m2 c' hb hi hop hsz hsem hl hho hcl hn =>
    cases hn with
    | ret he =>
      subst i
      change some (([] : List CV), w, Ctl.ret) = _ at hsem
      have houts : outs = [] :=
        (congrArg Prod.fst (Option.some.inj hsem)).symm
      have hmret := (rets_store hl houts hho hcl).symm
      have hew := congrArg (fun x : List CV × Arm.ArmState × Ctl => x.2.1) (Option.some.inj hsem)
      cases hew
      obtain ⟨ns, hpins⟩ := ctlCheck_rets hR.alloc.ok.2.2 hb hi
      have hops := operands_retsC ns
      rw [hpins, hops] at hop
      cases hop
      have hfilter : (((retOpsC ns).toArray.zip a).toList.filter (·.1.isUse)) =
          ((retOpsC ns).toArray.zip a).toList := by
        apply List.filter_eq_self.mpr
        intro q hq
        rw [Array.toList_zip] at hq
        have hmem := (List.of_mem_zip hq).1
        simp only [retOpsC] at hmem
        obtain ⟨_, _, he⟩ := List.mem_map.mp hmem
        rw [← he]
        rfl
      refine ⟨b, k, a, its, vb, _, by rw [hmret], hb, hi, ?_⟩
      have hlen : a.toList.length = ns.length := by simpa [retOpsC] using hsz
      rw [hpins, List.length_map, hfilter, Array.toList_zip, List.length_zip, hlen]
      simp [argPairsC, retOpsC]

/-- Recover the final instruction pins and pre-return world from the
allocated receipt trace. -/
theorem nativeReceipt_last_return {R : RL} (hR : R.Wf) {Rd : BitVec 64 → Prop}
    {start : MConf CV Arm.ArmState} {vals : List CV} {m' : Loc → CV} {w' : Arm.ArmState}
    (run : Star (MStep R.vc (E2E.nativeQSem R.F Rd R.ctx R.sem) ckeep R.rf)
      start (.ret vals m' w')) (hne : start ≠ .ret vals m' w') :
    ∃ b k a its m vb pins,
      Star (MStep R.vc (E2E.nativeQSem R.F Rd R.ctx R.sem) ckeep R.rf)
        start (.run ⟨b, .op k a :: its, m, w'⟩) ∧
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧
      pins.length = vals.length ∧
      m = m' ∧
      MStep R.vc (E2E.nativeQSem R.F Rd R.ctx R.sem) ckeep R.rf
        (.run ⟨b, .op k a :: its, m, w'⟩) (.ret vals m' w') := by
  obtain ⟨pred, hp, hlast⟩ := native_star_last run hne
  obtain ⟨b, k, a, its, vb, pins, rfl, hb, hi, hlen⟩ := nativeReceipt_return_step hR hlast
  exact ⟨b, k, a, its, m', vb, pins, hp, hb, hi, hlen, rfl, hlast⟩

open E2E in
/-- Compose a complete allocated receipt with concrete return execution.
No independently supplied return item or final world is needed. -/
theorem realizes_receipt_returnNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a) (hFrame : ∀ w, Ok w R.F)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc) (hPstep : ∀ s, P s → P (R.step s))
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0)
    {start : MConf CV Arm.ArmState} {s w : Arm.ArmState} {j : Nat}
    {ps : PState} {T : List Line} {m : Loc → CV} {vals : List CV}
    (run : Star (MStep R.vc (nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem) ckeep R.rf)
      start (.ret vals m w)) (hne : start ≠ .ret vals m w)
    (hkeep : ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r))
    (hops : ∀ c, Star (MStep R.vc (nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem)
      ckeep R.rf) start c →
      ∀ b k a its m w vb i, c = .run ⟨b, .op k a :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
        (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [] ∧ (IsQMemForm i → Ok w Y))
    (hq : QWA R s j ps T start) (hp : P s)
    (hLeaf : R.af.frame = false → xreg 29 s = xreg 29 R.s0 ∧ xreg 30 s = xreg 30 R.s0) :
    ∃ (n b k : Nat) (vb : VBlock) (pins : List (Reg × Reg)), let t := iterN R.step n s
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧
      pins.length = vals.length ∧
      (∀ i < n, R.GoodX (iterN R.step i s)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧ xreg 29 t = xreg 29 R.s0 ∧
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = w.mem addr) ∧ t.program = w.program ∧
      w.program = R.fb.program R.base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field w) ∧
      (∀ addr, R.G addr → t.mem addr = R.s0.mem addr) ∧
      ∀ (i : Nat) v p x, pins[i]? = some (v, p) → vals[i]? = some x → regVal t p = x := by
  obtain ⟨b, k, a, its, m0, vb, pins, hprefix, hb, hi, hlen, hm0, hret⟩ :=
    nativeReceipt_last_return hR run hne
  rw [nativeReceipt_sem_eq_of_frame hFrame] at hprefix hret hops
  obtain ⟨n, h⟩ :=
    realizes_run_returnNativeQ hR Ok hYF hC hT hTls hcov hPstep hent hprefix hops hq hp hLeaf hb hi
      (fun r hr => by rw [hm0]; exact hkeep r hr) hret
  exact ⟨n, b, k, vb, pins, hb, hi, hlen, h⟩

open E2E in
/-- The checked prologue supplies the first concrete emission witness.
The entry block cannot be a forwarding alias, even in a frameless leaf. -/
theorem nativeReceipt_init_witness {R : RL} (hR : R.Wf) {ra : BitVec 64}
    (hent : AbiCall R.fb R.base ra R.s0) {w : Arm.ArmState}
    (hbe : BodyEntryW R.F R.vc.EntryArg R.af R.s0 w) :
    ∃ n j ps, (∀ i < n, R.GoodX (iterN R.step i R.s0)) ∧
      QWA R (iterN R.step n R.s0) j ps []
        (MConf.init R.rf (locVal R.fr (iterN R.step n R.s0)) w) ∧
      ∀ r ∈ calleeSaved, locVal R.fr (iterN R.step n R.s0) (.reg r) = regVal R.s0 r := by
  obtain ⟨n, ht, hq, ha, hf⟩ := q_init hR hent hbe
  have hs : Qs R (iterN R.step n R.s0) 0 R.rf.blocks[0]!.toList
      (locVal R.fr (iterN R.step n R.s0)) w := by
    change _ ∨ ∃ items, R.rf.blocks[0]? = some items ∧ _ ∧
      QE R (iterN R.step n R.s0) (locVal R.fr (iterN R.step n R.s0)) w 0 at hq
    rcases hq with h | ⟨items, hit, rfl', hqe⟩
    · exact h
    · cases hqe with
      | std hit' hs =>
        rw [hit] at hit'; cases hit'
        rw [rfl']
        exact hs
      | fwd hvb hf _ _ _ _ _ _ _ _ _ =>
        obtain ⟨b, vb, _, _, _, _, _, _, _, hb, hl, hitb, hb0, _⟩ := RL.fwd_block hR hf
        exact (hb0 (RL.label_inj hR hb hitb hvb hit hl)).elim
  obtain ⟨j, vb, items, pre, code, X, ps, psm, ps2, seg, hs⟩ := hs
  refine ⟨n, j, ps, ht, .inl ⟨.inl ⟨rfl, vb, items, pre, code, X, psm, ps2, seg, hs⟩, ha⟩, ?_⟩
  intro r hr
  rcases calleeSaved_cases hr with ⟨i, rfl, h₁, h₂⟩ | ⟨i, rfl, h₁, h₂⟩
  · have hne : ∀ q, q < 32 → q ≠ i →
        Arm.StateField.GPR (rnum i) ≠ .GPR (BitVec.ofNat 5 q) :=
      fun q hq hqi e => rnum_ne (a := i) (b := q) (by omega) hq (Ne.symm hqi)
        (Arm.StateField.GPR.inj e)
    change (Arm.r (.GPR (rnum i)) _).setWidth 128 = _
    rw [hf _ (by simp) (hne 29 (by omega) (by omega)) (hne 31 (by omega) (by omega))
      (hne 16 (by omega) (by omega)) (hne 17 (by omega) (by omega)) (by simp)]
    rfl
  · change Arm.r (.SFP (rnum i)) _ = _
    rw [hf _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
    rfl

open E2E in
/-- Realize a returning allocated receipt from actual ABI entry, including
the prologue. The receipt can choose the initial location file only through
the concrete prologue state. -/
theorem realizes_entry_receipt_returnNativeQ {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hYF : ∀ a, R.F a → Y a) (hFrame : ∀ w, Ok w R.F)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredNativeQ R.ctx R.vc) (hPstep : ∀ s, P s → P (R.step s)) (hp : P R.s0)
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0)
    {w₀ : Arm.ArmState} {Post : List CV → Arm.ArmState → Prop}
    (hbe : BodyEntryW R.F R.vc.EntryArg R.af R.s0 w₀) :
    let step := MStep R.vc (nativeQSem R.F (fun a => ¬ Y a) R.ctx R.sem) ckeep R.rf
    (∀ file, ∃ vals m w, Star step (MConf.init R.rf file w₀) (.ret vals m w) ∧
      (∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (file (.reg r))) ∧ Post vals w) →
    (∀ file c, Star step (MConf.init R.rf file w₀) c →
      ∀ b k a its m w vb i, c = .run ⟨b, .op k a :: its, m, w⟩ →
        R.vc.blocks[b]? = some vb → vb.insts[k]? = some i →
        (∀ ctl, havocFrom i ctl = none) ∧ i.clobbers = [] ∧ (IsQMemForm i → Ok w Y)) →
    ∃ (n b k : Nat) (vb : VBlock) (pins : List (Reg × Reg)) (vals : List CV) (w : Arm.ArmState),
      let t := iterN R.step n R.s0
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧
      pins.length = vals.length ∧
      Post vals w ∧
      (∀ i < n, R.GoodX (iterN R.step i R.s0)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧ xreg 29 t = xreg 29 R.s0 ∧
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = w.mem addr) ∧ t.program = w.program ∧
      w.program = R.fb.program R.base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field w) ∧
      (∀ addr, R.G addr → t.mem addr = R.s0.mem addr) ∧
      ∀ (i : Nat) v p x, pins[i]? = some (v, p) → vals[i]? = some x → regVal t p = x := by
  intro step run hops
  obtain ⟨n₀, j, ps, ht₀, hq, hentry⟩ := nativeReceipt_init_witness hR hent hbe
  have hpN : ∀ n s, P s → P (iterN R.step n s) := by
    intro n s hs
    induction n generalizing s with
    | zero => exact hs
    | succ n ih => exact ih _ (hPstep _ hs)
  obtain ⟨vals, m, w, hrun, hsaves, hpost⟩ := run (locVal R.fr (iterN R.step n₀ R.s0))
  have hkeep : ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r) :=
    fun r hr => (hsaves r hr).trans (congrArg (ckeep r) (hentry r hr))
  obtain ⟨n, b, k, vb, pins, hb, hi, hlen, ht, hret⟩ :=
    realizes_receipt_returnNativeQ hR Ok hYF hFrame hC hT hTls hcov hPstep hent
      hrun (by intro he; cases he) hkeep (hops _) hq (hpN n₀ _ hp) (RL.leafRegs hR ht₀)
  exact ⟨n₀ + n, b, k, vb, pins, vals, w, hb, hi, hlen, hpost, trace_add (T := R.GoodX) ht₀ ht,
    by simpa only [iterN_add] using hret⟩

open E2E in
/-- Realize a returning VCode trace through the native epilogue using the
checker's terminal store, not a separately replayed allocation trace. -/
theorem realizes_nativeQ_checked_return {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) {Y : BitVec 64 → Prop}
    (hFrame : ∀ w, Ok w R.F)
    {ra : BitVec 64} (hent : AbiCall R.fb R.base ra R.s0)
    {s : Arm.ArmState} {c : MConf CV Arm.ArmState} {v : VConf CV Arm.ArmState}
    {last : VState CV Arm.ArmState} {vals : List CV} {w : Arm.ArmState}
    {rel : MConf CV Arm.ArmState → VConf CV Arm.ArmState → Prop}
    (hSim : IsSimulation R.vc R.rf
      (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep rel)
    (hReal : Realizes R.vc R.rf (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) ckeep R.step
      (fun t d => P t ∧ ∃ j ps T, QWA R t j ps T d) R.GoodX)
    (hprefix : Star (VStep R.vc (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok))) v (.run last))
    (hfinish : VStep R.vc (withQMem R.F (fun a => ¬ Y a) R.ctx (R.semGS Ok)) (.run last) (.ret vals w))
    (hkeep : ∀ m, rel (.ret vals m w) (.ret vals w) →
      ∀ r ∈ calleeSaved, ckeep r (m (.reg r)) = ckeep r (regVal R.s0 r))
    (hrel : rel c v) (hp : P s) {j : Nat} {ps : PState} {T : List Line}
    (hq : QWA R s j ps T c)
    (hLeaf : R.af.frame = false → xreg 29 s = xreg 29 R.s0 ∧ xreg 30 s = xreg 30 R.s0) :
    ∃ (n b k : Nat) (vb : VBlock) (pins : List (Reg × Reg)), let t := iterN R.step n s
      R.vc.blocks[b]? = some vb ∧ vb.insts[k]? = some (.rets pins) ∧ pins.length = vals.length ∧
      (∀ i < n, R.GoodX (iterN R.step i s)) ∧
      Arm.r .PC t = ra ∧ Arm.r .ERR t = .None ∧ spv t = spv R.s0 ∧ xreg 29 t = xreg 29 R.s0 ∧
      (∀ r ∈ calleeSaved, slotVal t r = slotVal R.s0 r) ∧
      (∀ addr, ¬ R.F addr → t.mem addr = w.mem addr) ∧ t.program = w.program ∧
      w.program = R.fb.program R.base ∧
      (∀ field, ¬ Masked field → field ≠ .GPR 29#5 → field ≠ .GPR 31#5 →
        Arm.r field t = Arm.r field w) ∧
      (∀ addr, R.G addr → t.mem addr = R.s0.mem addr) ∧
      ∀ (i : Nat) v p x, pins[i]? = some (v, p) → vals[i]? = some x → regVal t p = x := by
  obtain ⟨n, before, after, ht, _, ⟨j', ps', T', hq'⟩, _, hs, hr⟩ :=
    nativeQ_forward_before_return hSim hReal hprefix hfinish hrel hp hq
  cases after with
  | run _ => obtain ⟨_, h⟩ := hSim.run hr; cases h
  | halt _ => cases hSim.halt hr
  | ret outs m world =>
    cases hSim.ret hr
    have hs' := hs
    rw [← nativeReceipt_sem_eq_of_frame hFrame] at hs'
    obtain ⟨b, k, a, its, vb, pins, rfl, hb, hi, hlen⟩ := nativeReceipt_return_step hR hs'
    have hleaf : R.af.frame = false →
        xreg 29 (iterN R.step n s) = xreg 29 R.s0 ∧ xreg 30 (iterN R.step n s) = xreg 30 R.s0 := fun hf =>
      let h := RL.leafRegs hR ht hf
      ⟨h.1.trans (hLeaf hf).1, h.2.trans (hLeaf hf).2⟩
    obtain ⟨nr, htr, hpc, herr, hsp, hfp, hmem, hprog, hsave, hfield, hout⟩ :=
      realizes_returnNativeQ hR hent hq' hb hi hs (hkeep m hr) hleaf
    obtain ⟨_, hq''⟩ := qa_q hq'.qa
    have hw := (q_stRel hq'').world
    refine ⟨n + nr, b, k, vb, pins, hb, hi, hlen, trace_add ht htr, ?_⟩
    rw [iterN_add]
    exact ⟨hpc, herr, hsp, hfp, hsave, fun addr ha => by rw [hmem]; exact hw.2.1 addr ha,
      hprog.trans hw.2.2, hw.2.2.symm.trans (q_stRel hq'').prog,
      fun field hf h29 h31 => (hfield field hf h29 h31).trans (hw.1 field hf),
      fun addr ha => by rw [hmem]; exact (q_stRel hq'').gkeep addr ha, hout⟩

end Backend.Proof
