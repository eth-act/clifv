import FV.E2E.RegLevelCorrectCYSF
import FV.E2E.DeadCleanupRealizes

/-!
# The guarded value semantics and its realizer with the segment's lines (SEM1 #537, cleanup path)

The register-level two-run chain (`RL.jointSegT`, …, `RL.twoRunPRTN`) runs the guarded semantics
`RL.semGS Ok` (`csemV` under the read guard `WGuardS`) of `Compiled` code. The shipped compiler
uses the cleanup path (`CompiledCleanup`), whose code runs the value semantics `valueSemV`
(`DeadCleanupRealizes.lean`: pure producers and compares by their specification `mspec`, the
other forms by `csemV`). Here the guarded value semantics, with the same guard:

* `specForm_loadForm_npool`, `rdOk_pool`, `pGuard_pool`, `specForm_of_isCallI`, `valueSemVGS`,
  `valueSemVIGS`, `RL.valueSemGS` (+ `_inv`, `_nspec`, `RL.valueSemGS_agree`, `valueSemVGS_eqF`,
  `valueSemVIGS_eqF`);
* `QW.world_change`, `aInv_step_anySem`, `MConf.shapeEq_rfl`;
* **`realizes_value_allCWSF`**: `realizes_allCWSF` for `RL.valueSemGS` (as `realizes_value_allC`
  is `realizes_allC` for `RL.valueSem`). Each value step is matched by an `RL.semGS` step of the
  same configuration (a specification form by its `csem` step, whose world is related to the
  value step's by `SameWorld F`, `spec_mspec_csem`), realised by the same machine segment; the
  theorem also returns that `RL.semGS` step (`d₀`, shape-equal, at the same segment length), which
  is what `RL.InSeg` (the lock step's position premise) speaks of, so the lock premises of the
  two-run chain keep their legacy form.
-/

namespace Backend.Proof

open Backend E2E Backend.DeadCleanup Backend.Proof.Driver

/-- A specification form (pure producer or compare) other than the literal-pool load is not a
load form. (Since #1181 the literal-pool load `fpuLoad … (.const v)` is a pure form and a load
form, so the statement without `hnp`, `specForm_loadForm`, no longer holds:
`specForm (.fpuLoad .size64 (.vreg 0 .float) (.const 0) default) = true` and its `loadForm` is
`true`.) -/
theorem specForm_loadForm_npool {i : MInst} (h : specForm i = true)
    (hnp : ∀ sz rd v fl, i ≠ .fpuLoad sz rd (.const v) fl) : i.loadForm = false := by
  cases i
  case fpuLoad sz rd am fl =>
    cases am
    case const v => exact absurd rfl (hnp sz rd v fl)
    all_goals simp [specForm, pureForm, cmpForm] at h
  all_goals first | rfl | (simp [specForm, pureForm, cmpForm] at h)

/-- **The reads of a literal-pool load avoid every set** (`RdOk`'s first case) wherever its
specification is defined (#1181): `csem` runs it by `mspec` (`csem_pool_mspec`), which reads no
world. -/
theorem rdOk_pool {Y : BitVec 64 → Prop} {ctx : FnCtx} {X : ExtSem} {sz : ScalarSize} {rd : Reg}
    {v : Nat} {fl : Clif.MemFlags} {us : List CV} {w0 : Arm.ArmState}
    {r0 : List CV × Arm.ArmState × Ctl}
    (h : mspec ctx.slotBase (.fpuLoad sz rd (.const v) fl) us w0 = some r0) (w : Arm.ArmState) :
    ∃ r, csem Y ctx X (.fpuLoad sz rd (.const v) fl) us w = some r := by
  rw [csem_pool_mspec]
  rcases rd with ⟨d, _ | _⟩ | _ | _ | _ | _ <;> rcases us with _ | ⟨a, us⟩ <;>
    simp [mspec, ispec, ispecFP, amodeAddr] at h ⊢
  all_goals (by_cases hsz : sz = .size32 ∨ sz = .size64 <;> simp_all)

/-- **A literal-pool load is pair-guarded** (`PGuard`, `Y` = every address) at every pair of
worlds wherever its specification is defined (#1181). -/
theorem pGuard_pool {F : BitVec 64 → Prop} {ctx : FnCtx} {X : ExtSem} {sz : ScalarSize}
    {rd : Reg} {v : Nat} {fl : Clif.MemFlags} {us : List CV} {w0 : Arm.ArmState}
    {r0 : List CV × Arm.ArmState × Ctl}
    (h : mspec ctx.slotBase (.fpuLoad sz rd (.const v) fl) us w0 = some r0) (p : W2) :
    PGuard F ctx X (.fpuLoad sz rd (.const v) fl) us p :=
  ⟨fun _ => True, fun _ _ => trivial, fun _ _ => trivial, .inl (rdOk_pool h p.1),
    .inl (rdOk_pool h p.2)⟩

/-- A call is no specification form. -/
theorem specForm_of_isCallI {i : MInst} (h : i.isCallI = true) : specForm i = false := by
  cases i <;> first | rfl | (simp [MInst.isCallI] at h)

open Classical in
/-- **The guarded value semantics**: `valueSemV` where `WGuardS` holds, undefined elsewhere. -/
noncomputable def valueSemVGS (gv : Nat → String → Prop) (F : BitVec 64 → Prop) (ctx : FnCtx)
    (X : ExtSem) (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) : ISem CV Arm.ArmState :=
  fun i us w => if WGuardS F ctx X Ok i us w then valueSemV gv F ctx X i us w else none

/-- **The counted guarded value semantics.** -/
noncomputable def valueSemVIGS (gv : Nat → String → Prop) (F : BitVec 64 → Prop) (ctx : FnCtx)
    (X : ExtSemI) (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) :
    ISem CV (Arm.ArmState × Nat) :=
  ISem.counted fun n => valueSemVGS gv F ctx (X.at n) Ok

/-- The activation's guarded value semantics. -/
noncomputable def RL.valueSemGS (R : RL) (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop) :
    ISem CV Arm.ArmState :=
  valueSemVGS R.gv R.F R.ctx R.X Ok

section
variable {gv : Nat → String → Prop} {F : BitVec 64 → Prop} {ctx : FnCtx} {X : ExtSem}
  {Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop} {i : MInst} {us : List CV} {w : Arm.ArmState}
  {r : List CV × Arm.ArmState × Ctl}

theorem valueSemVGS_inv (h : valueSemVGS gv F ctx X Ok i us w = some r) :
    WGuardS F ctx X Ok i us w ∧ valueSemV gv F ctx X i us w = some r := by
  unfold valueSemVGS at h
  split at h
  · exact ⟨‹_›, h⟩
  · cases h

/-- Off the specification forms the guarded value semantics is the guarded one. -/
theorem valueSemVGS_nspec (hp : specForm i = false) :
    valueSemVGS gv F ctx X Ok i us w = csemVGS gv F ctx X Ok i us w := by
  simp only [valueSemVGS, csemVGS, valueSemV, hp, Bool.false_eq_true, ite_false]

end

/-- Two guarded value semantics of one activation agree where both are defined. -/
theorem RL.valueSemGS_agree {R : RL} {Ok Ok' : Arm.ArmState → (BitVec 64 → Prop) → Prop} :
    ∀ i us w r r', R.valueSemGS Ok' i us w = some r → R.valueSemGS Ok i us w = some r' →
      R.valueSemGS Ok' i us w = some r' := by
  intro i us w r r' h h'
  have e : r = r' := by
    have a := (valueSemVGS_inv h).2
    have b := (valueSemVGS_inv h').2
    rw [a] at b
    exact Option.some.inj b
  rw [h, e]

/-- **The guard at `Y := F` is no restriction**: `valueSemVGS … (fun _ Y => Y = F)` is
`valueSemV`. -/
theorem valueSemVGS_eqF (gv : Nat → String → Prop) (F : BitVec 64 → Prop) (ctx : FnCtx)
    (X : ExtSem) : valueSemVGS gv F ctx X (fun _ Y => Y = F) = valueSemV gv F ctx X := by
  funext i us w
  unfold valueSemVGS
  split
  · rfl
  · rename_i hg
    cases h : valueSemV gv F ctx X i us w with
    | none => rfl
    | some r =>
      refine absurd ⟨F, fun _ h => h, rfl, fun _ => ?_⟩ hg
      by_cases hp : specForm i = true
      · by_cases hpl : ∃ sz rd v fl, i = .fpuLoad sz rd (.const v) fl
        · obtain ⟨sz, rd, v, fl, rfl⟩ := hpl
          exact .inl (rdOk_pool (by simpa [valueSemV, hp] using h) w)
        · exact .inr (specForm_loadForm_npool hp fun sz rd v fl he => hpl ⟨sz, rd, v, fl, he⟩)
      · left
        refine ⟨r, csemV_sub (gv := gv) ?_⟩
        simpa [valueSemV, hp] using h

theorem valueSemVIGS_eqF (gv : Nat → String → Prop) (F : BitVec 64 → Prop) (ctx : FnCtx)
    (X : ExtSemI) :
    valueSemVIGS gv F ctx X (fun _ Y => Y = F) = ISem.counted fun n => valueSemV gv F ctx (X.at n) := by
  simp only [valueSemVIGS, valueSemVGS_eqF]

/-- `QW` admits a change of the configuration's world within `SameWorld F`. -/
theorem QW.world_change {R : RL} {s : Arm.ArmState} {j : Nat} {ps1 : PState} {T : List Line}
    {b : Nat} {its : List RItem} {m : Loc → CV} {w w' : Arm.ArmState}
    (hq : QW R s j ps1 T (.run ⟨b, its, m, w⟩)) (hw : SameWorld R.F w w') :
    QW R s j ps1 T (.run ⟨b, its, m, w'⟩) := by
  rcases hq with ⟨hT, vb, items, pre, code, Xl, psm, ps2, x, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, hst, h12, h13⟩ | ⟨hT, hf, hpc, hst⟩
  · exact .inl ⟨hT, vb, items, pre, code, Xl, psm, ps2, x, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, { hst with world := hst.world.trans hw }, h12, h13⟩
  · exact .inr ⟨hT, hf, hpc, { hst with world := hst.world.trans hw }⟩

/-- `QWA` admits a change of the configuration's world within `SameWorld F` (with `AInv` at the
new configuration). -/
theorem QWA.world_change {R : RL} {s : Arm.ArmState} {j : Nat} {ps1 : PState} {T : List Line}
    {b : Nat} {its : List RItem} {m : Loc → CV} {w w' : Arm.ArmState}
    (hq : QWA R s j ps1 T (.run ⟨b, its, m, w⟩)) (hw : SameWorld R.F w w')
    (hA : AInv R (.run ⟨b, its, m, w'⟩)) : QWA R s j ps1 T (.run ⟨b, its, m, w'⟩) := by
  rcases hq with ⟨hq, -⟩ | ⟨mt, D, hq, hm, ht⟩
  · exact .inl ⟨hq.world_change hw, hA⟩
  · exact .inr ⟨mt, D, hq.world_change hw, hm, ht⟩

/-- `QWA` at an instruction other than a `Rets` is `QW ∧ AInv` (a return tail ends at its
`Rets`; `qa_op`). -/
theorem QWA.op {R : RL} {s : Arm.ArmState} {j : Nat} {ps1 : PState} {T : List Line} {b k : Nat}
    {a : Array Loc} {its : List RItem} {m : Loc → CV} {w : Arm.ArmState}
    (h : QWA R s j ps1 T (.run ⟨b, .op k a :: its, m, w⟩)) {vb : VBlock} {i : MInst}
    (hvb : R.vc.blocks[b]? = some vb) (hi : vb.insts[k]? = some i) (hnr : ∀ us, i ≠ .rets us) :
    QW R s j ps1 T (.run ⟨b, .op k a :: its, m, w⟩) ∧ AInv R (.run ⟨b, .op k a :: its, m, w⟩) := by
  rcases h with h | h
  · exact h
  · simp only [RetTailW] at h
    obtain ⟨_mt, _D, _hq, _hm, vb', pend, k', a', rest, us, hvb', he, hk', htl⟩ := h
    rcases pend with _ | ⟨it, pend⟩
    · simp only [List.nil_append, List.cons.injEq, RItem.op.injEq] at he
      obtain ⟨⟨rfl, -⟩, -⟩ := he
      rw [hvb] at hvb'; cases hvb'
      rw [hi] at hk'; cases hk'
      exact absurd rfl (hnr us)
    · simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      simp [retTailOk, RItem.restoreReg, RItem.isRestore, RItem.avoids] at htl

/-- `AInv` is kept by every step of the allocated code from a `Q` state, in any semantics. -/
theorem aInv_step_anySem {R : RL} {sem : ISem CV Arm.ArmState} (hR : R.Wf)
    {s : Arm.ArmState} {c c' : MConf CV Arm.ArmState}
    (hq : Q R s c) (hA : AInv R c) (h : MStep R.vc sem ckeep R.rf c c') : AInv R c' := by
  have hck := (hR.alloc.ok).2.2
  cases h with
  | @move b src dst its m w =>
    intro hb hop
    subst hb
    obtain ⟨items, pre, hit, hsplit⟩ := Q.split hq
    obtain ⟨hmv, hrd⟩ := ctlCheck_before hck hit hsplit hop
    have hA' := hA rfl (by obtain ⟨a, ha⟩ := hop; exact ⟨a, List.mem_cons_of_mem _ ha⟩)
    intro r hr
    have hne : Loc.reg r ≠ dst := by
      intro e; subst e; simp [RItem.regDst] at hrd
    rw [upd_other hne]
    exact hA' r hr
  | op _ _ _ _ _ _ _ _ hn =>
    cases hn with
    | next =>
      intro hb hop
      subst hb
      obtain ⟨items, pre, hit, hsplit⟩ := Q.split hq
      have := (ctlCheck_before hck hit hsplit hop).1
      simp [RItem.isMove] at this
    | goto _ hs _ =>
      intro hb
      exact absurd hb (ctlCheck_succ hck hs)
    | ret => trivial
    | halt => trivial

theorem MConf.shapeEq_rfl {V W : Type} : ∀ c : MConf V W, MConf.ShapeEq c c
  | .run ⟨_, _, _, _⟩ => ⟨rfl, rfl⟩
  | .ret .. => trivial
  | .halt _ => trivial

set_option maxHeartbeats 4000000 in
/-- **`realizes_allCWSF` for the guarded value semantics** (module doc): besides the value step's
target `c''`, the `RL.semGS` step `d₀` the segment realises (shape-equal to `c''`, the same
segment length). -/
theorem realizes_value_allCWSFQSelect {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCoveredQSelect R.ctx R.vc) {s : Arm.ArmState} {j : Nat} {ps1 : PState} {T : List Line}
    {c c' : MConf CV Arm.ArmState} (hq : QWA R s j ps1 T c) (hP : P s)
    (hG : MStep R.vc (R.valueSemGS Ok) ckeep R.rf c c') :
    ∃ n c'' d₀, MStep R.vc (R.valueSemGS Ok) ckeep R.rf c c'' ∧
      MStep R.vc (R.semGS Ok) ckeep R.rf c d₀ ∧ MConf.ShapeEq d₀ c'' ∧
      MConf.ShapeEq c'' c' ∧
      QWA R (iterN R.step n s) (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).1
        (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).2.1
        (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).2.2 c'' ∧
      (∀ i < n, R.GoodX (iterN R.step i s) ∧ R.WReadsIn Ok (iterN R.step i s)) ∧
      countIn R.CallSt R.step s n = opCalls R.vc c ∧ R.SegLenA j ps1 T c c'' s n ∧
      R.SegLenA j ps1 T c d₀ s n ∧ R.FRFree s n := by
  cases hG with
  | move =>
    obtain ⟨n, c'', hm, hsh, hq', ht, hcnt, hs, hf⟩ :=
      realizes_allCWSFQSelect hR Ok hC hT hTls hcov hq hP MStep.move
    cases hm with
    | move => exact ⟨n, _, _, MStep.move, MStep.move, ⟨rfl, rfl⟩, hsh, hq', ht, hcnt, hs, hs, hf⟩
  | @op b k allocs its m w vb i ops outs outs' w' ctl m2 c' hb hi hop hsz hs hl hho hcl hn =>
    obtain ⟨hg, hsV⟩ := valueSemVGS_inv hs
    by_cases hp : specForm i = true
    · obtain ⟨hqw, hA⟩ := QWA.op hq hb hi fun us e => by
        subst e; simp [specForm, pureForm, cmpForm] at hp
      have hspec : mspec R.ctx.slotBase i
          (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w = some (outs, w', ctl) := by
        simpa [valueSemV, hp] using hsV
      have hc := mspec_spec_next hp hspec
      subst ctl
      obtain ⟨wc, hconcrete, hworld⟩ := spec_mspec_csem (F := R.F) (X := R.X) hp hspec
      have hsem0 : R.sem i
          (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w = some (outs, wc, .next) := by
        rw [R.sem_eq]
        · exact hconcrete
        · intro info he; subst i; simp [specForm, pureForm, cmpForm] at hp
        · intro info ti he; subst i; simp [specForm, pureForm, cmpForm] at hp
      have hsem : R.semGS Ok i
          (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w = some (outs, wc, .next) := by
        simp only [RL.semGS, csemVGS, hg, ↓reduceIte]
        exact hsem0
      cases hn with
      | next hk =>
        have hold : MStep R.vc (R.semGS Ok) ckeep R.rf
            (.run ⟨b, .op k allocs :: its, m, w⟩)
            (.run ⟨b, its, writeM m2
              ((((ops.zip allocs).toList.filter (·.1.isDef)).zip outs').filter (·.1.1.isLate)), wc⟩) :=
          MStep.op hb hi hop hsz hsem hl hho hcl (MNext.next hk)
        obtain ⟨n, c'', hactual, -, hq', ht, hcnt, hs', hf⟩ :=
          realizes_allCWSFQSelect hR Ok hC hT hTls hcov (.inl ⟨hqw, hA⟩) hP hold
        cases hactual with
        | @op _ _ _ _ _ _ vb' i' ops' os os' ww ct m3 cc hb' hi' hop' hsz' hsem' hl' hho' hcl' hn' =>
          rw [hb] at hb'; cases hb'
          rw [hi] at hi'; cases hi'
          rw [hop] at hop'; cases hop'
          rw [hsem] at hsem'; cases hsem'
          cases hn' with
          | next hk' =>
            have hnew : MStep R.vc (R.valueSemGS Ok) ckeep R.rf
                (.run ⟨b, .op k allocs :: its, m, w⟩)
                (.run ⟨b, its, writeM m3
                  ((((ops.zip allocs).toList.filter (·.1.isDef)).zip os').filter (·.1.1.isLate)), w'⟩) :=
              MStep.op hb hi hop hsz hs hl hho' hcl' (MNext.next hk')
            exact ⟨n, _, _, hnew, MStep.op hb hi hop hsz hsem hl hho' hcl' (MNext.next hk'),
              ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
              QWA.world_change hq' hworld (aInv_step_anySem hR hqw.q hA hnew), ht, hcnt, hs', hs', hf⟩
    · have hnsp : specForm i = false := by simpa using hp
      have hsG : R.semGS Ok i (((ops.zip allocs).toList.filter (·.1.isUse)).map (m ·.2)) w =
          some (outs, w', ctl) := by
        have := hs
        simp only [RL.valueSemGS, valueSemVGS_nspec hnsp] at this
        exact this
      obtain ⟨n, c'', hactual, hsh, hq', ht, hcnt, hs', hf⟩ :=
        realizes_allCWSFQSelect hR Ok hC hT hTls hcov hq hP (MStep.op hb hi hop hsz hsG hl hho hcl hn)
      cases hactual with
      | @op _ _ _ _ _ _ vb' i' ops' os os' ww ct m3 cc hb' hi' hop' hsz' hsem' hl' hho' hcl' hn' =>
        rw [hb] at hb'; cases hb'
        rw [hi] at hi'; cases hi'
        have hnew : MStep R.vc (R.valueSemGS Ok) ckeep R.rf (.run ⟨b, .op k allocs :: its, m, w⟩) _ :=
          MStep.op hb hi hop' hsz' (by simp only [RL.valueSemGS, valueSemVGS_nspec hnsp]; exact hsem')
            hl' hho' hcl' hn'
        exact ⟨n, _, _, hnew, MStep.op hb hi hop' hsz' hsem' hl' hho' hcl' hn',
          MConf.shapeEq_rfl _, hsh, hq', ht, hcnt, hs', hs', hf⟩

theorem realizes_value_allCWSF {R : RL} (hR : R.Wf) {P : Arm.ArmState → Prop}
    (Ok : Arm.ArmState → (BitVec 64 → Prop) → Prop)
    (hC : CalleeOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hT : R.vc.hasTryCall = true →
      CalleeTryOkGP P R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    (hcov : FormsCovered R.ctx R.vc) {s : Arm.ArmState} {j : Nat} {ps1 : PState} {T : List Line}
    {c c' : MConf CV Arm.ArmState} (hq : QWA R s j ps1 T c) (hP : P s)
    (hG : MStep R.vc (R.valueSemGS Ok) ckeep R.rf c c') :
    ∃ n c'' d₀, MStep R.vc (R.valueSemGS Ok) ckeep R.rf c c'' ∧
      MStep R.vc (R.semGS Ok) ckeep R.rf c d₀ ∧ MConf.ShapeEq d₀ c'' ∧
      MConf.ShapeEq c'' c' ∧
      QWA R (iterN R.step n s) (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).1
        (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).2.1
        (R.nextW j ps1 T c c'' (Arm.r .PC (iterN R.step n s))).2.2 c'' ∧
      (∀ i < n, R.GoodX (iterN R.step i s) ∧ R.WReadsIn Ok (iterN R.step i s)) ∧
      countIn R.CallSt R.step s n = opCalls R.vc c ∧ R.SegLenA j ps1 T c c'' s n ∧
      R.SegLenA j ps1 T c d₀ s n ∧ R.FRFree s n :=
  realizes_value_allCWSFQSelect hR Ok hC hT hTls
    (fun b vb k i hb hi => (hcov b vb k i hb hi).imp_right (Or.imp_right Or.inl)) hq hP hG

end Backend.Proof
