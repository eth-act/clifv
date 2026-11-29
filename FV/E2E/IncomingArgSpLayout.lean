import FV.Arm.ProgramKeep
import FV.Backend.IncomingArgSpLayout
import FV.E2E.IncomingArgSp
import FV.E2E.RegLevelGoodX
import FV.E2E.ExecFrame

/-!
# Whole runs of the optional same-size incoming stack-argument patch

The model and patched machine fetch their own binary and agree on registers and memory outside
`Z` (which can contain the rewritten text bytes). For each ordinary step we use the decoded
instruction's existing memory-frame theorem. At a patched line the decoded FP and SP instructions
execute identically by the frame invariant. No external-call or TLS hook is transported here.
-/

namespace Backend.IncomingArgSp
open Backend.Proof E2E E2E.ExecFrame

/-- Certificate on one legacy machine state. Reads must avoid the region where the two loaded
images may differ. The body frame and SP alignment are needed only at lines that are replaced. -/
structure StepCert (slotBase size : Nat) (fa : FnAsm) (lm : Std.HashMap Lbl Nat)
    (base : BitVec 64) (Z : BitVec 64 → Prop) (s : Arm.ArmState) : Prop where
  err : Arm.r .ERR s = .None
  line : ∃ j x trap, fa.lines.toList[j]? = some (.ins x trap) ∧
    Arm.r .PC s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j) ∧ x.hooked = false ∧
    (∀ a, x.toArmInst ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩ = .ok a →
      Avoids Z (E2E.ExecBytes.MemReads a s)) ∧
    ((linePatch? ⟨fa.k, slotBase⟩ size x).isSome = true →
      xreg 29 s = spOf s + BitVec.ofNat 64 size ∧ Arm.CheckSPAlignment s)

/-- Reuse the register-level run's read and instruction-placement facts. A body `StRel`
is required only at replaced instructions, not in the prologue or epilogue. -/
theorem StepCert.of_goodX {R : RL} (hR : R.Wf) {s : Arm.ArmState} {Z : BitVec 64 → Prop}
    (h : R.GoodX s) (hHook : ∀ x, R.AtLine s x → x.hooked = false)
    (hZ : ∀ a, R.ReadOk a → ¬ Z a)
    (hFrame : ∀ x, R.AtLine s x →
      (linePatch? R.ctx R.af.frameSize x).isSome = true →
      R.af.frame = true ∧ ∃ m w, StRel R s m w) :
    StepCert R.af.slotBase R.af.frameSize R.fa R.lm R.base Z s := by
  obtain ⟨x, hx, _⟩ := h.line
  obtain ⟨j, tr, hj, hpc⟩ := hx
  have hx : R.AtLine s x := ⟨j, tr, hj, hpc⟩
  refine ⟨h.err, j, x, tr, hj, hpc, hHook x hx, ?_, ?_⟩
  · intro a ha p hp k hk
    have he := RL.envL_eq hR j
    exact hZ _ (h.reads j x tr hj hpc (hHook x hx) a (he.symm ▸ ha) p hp k hk)
  · intro hp
    obtain ⟨hf, m, w, hs⟩ := hFrame x hx hp
    exact ⟨fp_eq_of_stRel hf hs, hs.align⟩

/-- Success from the executable producer provides actual layout of its patched assembly. -/
theorem patchBinary_spec {slotBase size : Nat} {fa fa' : FnAsm} {fb' : FnBin}
    (hpatch : patchBinary slotBase size fa = .ok (fa', fb')) :
    fa' = patchLayout slotBase size fa ∧ fa'.layout = .ok fb' := by
  simp only [patchBinary, bind, Except.bind] at hpatch
  split at hpatch
  · cases hpatch
  rename_i b hb
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpatch
  obtain ⟨rfl, rfl⟩ := hpatch
  exact ⟨rfl, hb⟩

theorem patchLayout_traps {slotBase size : Nat} {fa : FnAsm} {fb fb' : FnBin}
    (hl : fa.layout = .ok fb) (hl' : (patchLayout slotBase size fa).layout = .ok fb') :
    fb'.traps = fb.traps :=
  (FnAsm.layout_traps hl').1.trans (FnAsm.layout_traps hl).1.symm

/-- The patch keeps the same number of binary words; both binaries use the ordinary encoder. -/
theorem patchLayout_words_size {slotBase size : Nat} {fa : FnAsm} {fb fb' : FnBin}
    (hl : fa.layout = .ok fb) (hl' : (patchLayout slotBase size fa).layout = .ok fb') :
    fb'.words.size = fb.words.size := by
  have hu := (FnAsm.layout_size hl).1
  have hv := (FnAsm.layout_size hl').1
  change 4 * fb'.words.size = fa.size at hv
  omega

/-- A changed word must be a selected FP-relative load. Data, labels, and all other words
retain their exact encoding, not merely their byte offsets. -/
theorem changed_word {slotBase size : Nat} {fa : FnAsm} {fb fb' : FnBin}
    {lm : Std.HashMap Lbl Nat} (hl : fa.layout = .ok fb)
    (hl' : (patchLayout slotBase size fa).layout = .ok fb')
    (hm : labelOffsets fa.lines = .ok lm) {k : Nat} {w : BitVec 32}
    (hw : fb.words[k]? = some w) (hdiff : fb'.words[k]? ≠ some w) :
    ∃ j x trap, fa.lines.toList[j]? = some (.ins x trap) ∧
      lineOffset fa.lines.toList j = 4 * k ∧
      (linePatch? ⟨fa.k, slotBase⟩ size x).isSome = true := by
  obtain ⟨j, ln, hj, hnon, ho, hen⟩ := FnAsm.layout_word_inv hl hm hw
  have hj' := patchLayout_get slotBase size fa j
  rw [hj] at hj'
  have hm' := (patchLayout_labels slotBase size fa).trans hm
  have hsame : patchLine ⟨fa.k, slotBase⟩ size ln ≠ ln := by
    intro he
    rw [Option.map_some, he] at hj'
    obtain ⟨_, w', henc, hw'⟩ := FnAsm.layout_word hl' hm' hj' hnon
    rw [patchLayout_offset, ho] at henc hw'
    rw [Nat.mul_div_cancel_left _ (by decide)] at hw'
    rw [hen] at henc
    cases henc
    exact hdiff hw'
  cases ln with
  | ins x trap =>
    refine ⟨j, x, trap, hj, ho, ?_⟩
    cases hv : linePatch? ⟨fa.k, slotBase⟩ size x
    · exact (hsame (by simp [patchLine, hv])).elim
    · rfl
  | _ => exact (hsame rfl).elim

private theorem step_sim {slotBase size : Nat} {fa : FnAsm} {fb fb' : FnBin} {X : ExtSem}
    {H : ArmHooks} {base : BitVec 64} {lm : Std.HashMap Lbl Nat} {s t : Arm.ArmState}
    {Z : BitVec 64 → Prop} (hl : fa.layout = .ok fb)
    (hl' : (patchLayout slotBase size fa).layout = .ok fb') (hm : labelOffsets fa.lines = .ok lm)
    (hfit : 4 * fb.words.size ≤ 2 ^ 64) (hp : s.program = fb.program base)
    (hp' : t.program = fb'.program base) (hs : SimR Z s t)
    (h : StepCert slotBase size fa lm base Z s) :
    SimR Z (ArmStepX X H fa s) (ArmStepX X H (patchLayout slotBase size fa) t) ∧
      (ArmStepX X H fa s).program = fb.program base ∧
      (ArmStepX X H (patchLayout slotBase size fa) t).program = fb'.program base := by
  obtain ⟨j, x, trap, hj, hpc, hx, hread, hframe⟩ := h.line
  have hm' : labelOffsets (patchLayout slotBase size fa).lines = .ok lm :=
    (patchLayout_labels slotBase size fa).trans hm
  have hfit' : 4 * fb'.words.size ≤ 2 ^ 64 := by rwa [patchLayout_words_size hl hl']
  have hpc' : Arm.r .PC t = base + BitVec.ofNat 64
      (lineOffset (patchLayout slotBase size fa).lines.toList j) := by
    rw [patchLayout_offset, hs.1 .PC, hpc]
  have he' : Arm.r .ERR t = .None := (hs.1 .ERR).trans h.err
  obtain ⟨a, ha, hmstep⟩ := armStepX_ins (X := X) (H := H) hl hm hfit hj hx hp hpc h.err
  have hread' := hread _ ha
  have hj' := patchLayout_get slotBase size fa j
  rw [hj] at hj'
  simp only [Option.map_some, patchLine] at hj'
  cases hv : linePatch? ⟨fa.k, slotBase⟩ size x with
  | none =>
    simp only [hv, Option.elim_none] at hj'
    obtain ⟨a', ha', hstep'⟩ := armStepX_ins (X := X) (H := H) hl' hm' hfit' hj' hx hp' hpc' he'
    rw [patchLayout_offset, ha] at ha'
    cases ha'
    rw [hmstep, hstep']
    exact ⟨exec_simR a hs hread', (Arm.ProgKeep.exec_inst_program ..).trans hp,
      (Arm.ProgKeep.exec_inst_program ..).trans hp'⟩
  | some entry =>
    obtain ⟨i, y⟩ := entry
    simp only [hv, Option.elim_some, Prod.snd] at hj'
    obtain ⟨hf, halign⟩ := hframe (by simp [hv])
    have hsp : spOf t = spOf s := hs.1 (.GPR 31#5)
    have ht : xreg 29 t = spOf t + BitVec.ofNat 64 size :=
      (hs.1 (.GPR 29#5)).trans (hf.trans (congrArg (· + BitVec.ofNat 64 size) hsp.symm))
    have hta : Arm.CheckSPAlignment t := align_of_sp hsp halign
    obtain ⟨t₀, t₁, p₀, p₁, h₀, h₁, hne⟩ := linePatch_spec hv
    obtain ⟨a₀, a₁, henc, henc', _, hy, hsame⟩ := encoded_replacement
      (env := ⟨lineOffset fa.lines.toList j, (lm[·]?)⟩) h₀ h₁ hne ht hta
    obtain ⟨b, hb, htstep⟩ := armStepX_ins (X := X) (H := H) hl' hm' hfit' hj' hy hp' hpc' he'
    rw [ha] at henc
    rw [patchLayout_offset, henc'] at hb
    cases henc
    cases hb
    rw [hmstep, htstep]
    exact ⟨by rw [← hsame]; exact exec_simR a hs hread', (Arm.ProgKeep.exec_inst_program ..).trans hp,
      (Arm.ProgKeep.exec_inst_program ..).trans hp'⟩

/-- A complete certified finite run of the original machine is reproduced, step for step, by
its executable output after applying `patchBinary`. Each machine retains its own loaded program
throughout, and the same registers and exterior memory are observed at every prefix. -/
theorem simulate_run {slotBase size : Nat} {fa : FnAsm} {fb : FnBin} {fa' : FnAsm} {fb' : FnBin}
    {X : ExtSem} {H : ArmHooks} {base : BitVec 64} {lm : Std.HashMap Lbl Nat}
    {Z : BitVec 64 → Prop} {s t : Arm.ArmState} (n : Nat)
    (hl : fa.layout = .ok fb) (hpatch : patchBinary slotBase size fa = .ok (fa', fb'))
    (hm : labelOffsets fa.lines = .ok lm) (hfit : 4 * fb.words.size ≤ 2 ^ 64)
    (hp : s.program = fb.program base) (hp' : t.program = fb'.program base) (hs : SimR Z s t)
    (hcert : ∀ k < n, StepCert slotBase size fa lm base Z (iterN (ArmStepX X H fa) k s)) :
    ∀ k ≤ n, SimR Z (iterN (ArmStepX X H fa) k s) (iterN (ArmStepX X H fa') k t) ∧
      (iterN (ArmStepX X H fa) k s).program = fb.program base ∧
      (iterN (ArmStepX X H fa') k t).program = fb'.program base := by
  obtain ⟨rfl, hb⟩ := patchBinary_spec hpatch
  intro k
  induction k with
  | zero => intro _; exact ⟨hs, hp, hp'⟩
  | succ k ih =>
    intro hk
    obtain ⟨hi, hp₁, hp₂⟩ := ih (by omega)
    simp only [show ∀ (f : Arm.ArmState → Arm.ArmState) u,
      iterN f (k + 1) u = f (iterN f k u) by intro f u; rw [iterN_add]; rfl]
    exact step_sim hl hb hm hfit hp₁ hp₂ hi (hcert k (by omega))

/-- Transfer an ABI return and exterior-memory observations to the actual patched binary.
`hcert` covers the legacy run only; the theorem needs no conjecture about a patched run. -/
theorem simulate_return {slotBase size : Nat} {fa : FnAsm} {fb : FnBin} {fa' : FnAsm} {fb' : FnBin}
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {lm : Std.HashMap Lbl Nat}
    {Z : BitVec 64 → Prop} {s t : Arm.ArmState} (n : Nat)
    (hl : fa.layout = .ok fb) (hpatch : patchBinary slotBase size fa = .ok (fa', fb'))
    (hm : labelOffsets fa.lines = .ok lm) (hfit : 4 * fb.words.size ≤ 2 ^ 64)
    (hp : s.program = fb.program base) (hp' : t.program = fb'.program base) (hs : SimR Z s t)
    (hcert : ∀ k < n, StepCert slotBase size fa lm base Z (iterN (ArmStepX X H fa) k s))
    (hret : ArmRet ra s (iterN (ArmStepX X H fa) n s)) :
    ArmRet ra t (iterN (ArmStepX X H fa') n t) ∧
      SimR Z (iterN (ArmStepX X H fa) n s) (iterN (ArmStepX X H fa') n t) := by
  have h := (simulate_run (X := X) (H := H) n hl hpatch hm hfit hp hp' hs hcert n (Nat.le_refl n)).1
  exact ⟨⟨(h.1 .PC).trans hret.pc, (h.1 .ERR).trans hret.err,
    (h.1 (.GPR 31#5)).trans (hret.sp.trans (hs.1 (.GPR 31#5)).symm),
    fun r hr => (h.1 (.GPR _)).trans ((hret.savedX r hr).trans (hs.1 (.GPR _)).symm),
    fun r h8 h16 => (congrArg (·.setWidth 64) (h.1 (.SFP _))).trans
      ((hret.savedV r h8 h16).trans (congrArg (·.setWidth 64) (hs.1 (.SFP _))).symm)⟩, h⟩

end Backend.IncomingArgSp
