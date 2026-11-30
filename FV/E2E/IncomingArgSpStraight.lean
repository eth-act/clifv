import FV.E2E.IncomingArgSpLayout
import FV.E2E.RegLevelFrame
import FV.Backend.Proof.RegallocTac
import FV.E2E.DeadCleanupRegLevel

/-!
# Static frame certificate for a straight-line incoming-argument function

The verifier accepts a single block with the ordinary prologue and epilogue, and a body made
of supported one-word operations that preserve x29, SP and memory. It does not inspect the
source name or recognize a fixed sequence of register assignments.
-/

namespace Backend.IncomingArgSp
open Backend.Proof E2E E2E.ExecFrame

private def regOk : Reg → Bool
  | .x n => n < 29
  | _ => false

private def readBase : Reg → Bool
  | .sp => true
  | .x n => n ≤ 30
  | _ => false

private def shortMode (b : Nat) : AMode → Bool
  | .unscaled r o => readBase r && decide (-256 ≤ o ∧ o < 256)
  | .unsignedOffset r o => readBase r && decide (o % b = 0 ∧ o / b < 4096)
  | _ => false

private def bodyInsn : Insn → Bool
  | .load op d m => regOk d && decide (op ≠ .fpuLoad128) && shortMode op.bytes m
  | .fpuLoad sz (.v d) m => decide (d < 32 ∧ (sz = .size32 ∨ sz = .size64)) && shortMode sz.bytes m
  | .aluRRR .add _ d n m | .aluRRRExtend .add true d n m .uxtw =>
    regOk d && regOk n && regOk m
  | .aluImm12 .add _ d n imm => regOk d && regOk n && decide (imm.bits < 4096)
  | .mov _ d n => regOk d && regOk n
  | _ => false

private def bodyLine : Line → Bool
  | .ins x none => bodyInsn x
  | _ => false

private theorem regOk_spec {r : Reg} (h : regOk r = true) : ∃ n, r = .x n ∧ n < 29 := by
  cases r <;> simp_all [regOk]

private theorem shortMode_spec {b : Nat} {m : AMode} (h : shortMode b m = true) : FinalAM b m := by
  have hb : ∀ r, readBase r = true → BaseOk r := by intro r; cases r <;> simp [readBase, BaseOk]
  cases m <;> simp only [shortMode, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
  · exact ⟨hb _ h.1, h.2⟩
  · exact ⟨hb _ h.1, h.2⟩

private def BodyEffect (s t : Arm.ArmState) : Prop :=
  Arm.r .PC t = Arm.r .PC s + 4#64 ∧ Arm.r .ERR t = Arm.r .ERR s ∧
  spOf t = spOf s ∧ xreg 29 t = xreg 29 s ∧ t.mem = s.mem

private theorem effect_dest {d : Nat} (hd : d < 29) (s : Arm.ArmState) (v : BitVec 64) :
    BodyEffect s (Arm.w .PC (Arm.r .PC s + 4#64) (Arm.w (.GPR (rnum d)) v s)) := by
  have h29 : 29#5 ≠ rnum d := rnum_ne (by decide) (by omega) (by omega)
  have h31 : 31#5 ≠ rnum d := rnum_ne (by decide) (by omega) (by omega)
  simp [BodyEffect, spOf, xreg, Arm.r_of_w_same, Arm.r_of_w_different, Arm.ArmState.mem_w_eq_mem,
    h29, h31]

private theorem effect_vec (d : Nat) (s : Arm.ArmState) (v : BitVec 128) :
    BodyEffect s (Arm.w .PC (Arm.r .PC s + 4#64) (Arm.w (.SFP (rnum d)) v s)) := by
  simp [BodyEffect, spOf, xreg, Arm.r_of_w_same, Arm.r_of_w_different, Arm.ArmState.mem_w_eq_mem]

private theorem bodyInsn_sound (env : Env) (x : Insn) (h : bodyInsn x = true) (s : Arm.ArmState)
    (hal : Arm.CheckSPAlignment s) : ∃ a, x.toArmInst env = .ok a ∧ x.hooked = false ∧
      BodyEffect s (Arm.exec_inst a s) := by
  cases x with
  | load op r m =>
    simp only [bodyInsn, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hreg, hop⟩, hm⟩ := h
    obtain ⟨d, rfl, hd⟩ := regOk_spec hreg
    obtain ⟨a, ha, hex⟩ := exec_load_line env ⟨0, 0⟩ op hop d (by omega) m (shortMode_spec hm) s
      (fun _ => hal)
    exact ⟨a, ha, rfl, hex ▸ effect_dest hd s _⟩
  | fpuLoad sz r m =>
    cases r <;> simp only [bodyInsn, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    rename_i d
    obtain ⟨⟨hd, hs⟩, hm⟩ := h
    obtain ⟨a, ha, hex⟩ := exec_fpuLoad_line env ⟨0, 0⟩ sz hs d hd m (shortMode_spec hm) s
      (fun _ => hal)
    exact ⟨a, ha, rfl, hex ▸ effect_vec d s _⟩
  | aluRRR op sf d n m =>
    cases op <;> simp only [bodyInsn, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨hregD, hregN⟩, hregM⟩ := h
    obtain ⟨d, rfl, hd⟩ := regOk_spec hregD
    obtain ⟨n, rfl, hn⟩ := regOk_spec hregN
    obtain ⟨m, rfl, hm⟩ := regOk_spec hregM
    refine ⟨_, by simp [csimp_rules, show d ≤ 30 by omega, show n ≤ 30 by omega,
      show m ≤ 30 by omega, bind, Except.bind, pure, Except.pure]; rfl, rfl, ?_⟩
    cases sf <;> simp [csimp_rules, ne31_of hd, ne31_of hn, ne31_of hm]
    all_goals first | exact effect_dest hd s _ | (rw [Arm.w_of_w_commute (by simp)]; exact effect_dest hd s _)
  | aluRRRExtend op sf d n m e =>
    cases op <;> cases sf <;> cases e <;> simp only [bodyInsn, Bool.and_eq_true, Bool.false_eq_true] at h
    obtain ⟨⟨hregD, hregN⟩, hregM⟩ := h
    obtain ⟨d, rfl, hd⟩ := regOk_spec hregD
    obtain ⟨n, rfl, hn⟩ := regOk_spec hregN
    obtain ⟨m, rfl, hm⟩ := regOk_spec hregM
    refine ⟨_, by simp [csimp_rules, show d ≤ 30 by omega, show n ≤ 30 by omega,
      show m ≤ 30 by omega, bind, Except.bind, pure, Except.pure]; rfl, rfl, ?_⟩
    simp [csimp_rules, ne31_of hd, ne31_of hn, ne31_of hm]
    first | exact effect_dest hd s _ | (rw [Arm.w_of_w_commute (by simp)]; exact effect_dest hd s _)
  | aluImm12 op sf d n imm =>
    cases op <;> simp only [bodyInsn, Bool.and_eq_true, Bool.false_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hregD, hregN⟩, hi⟩ := h
    obtain ⟨d, rfl, hd⟩ := regOk_spec hregD
    obtain ⟨n, rfl, hn⟩ := regOk_spec hregN
    refine ⟨_, by simp [csimp_rules, show d ≤ 30 by omega, show n ≤ 30 by omega,
      hi, bind, Except.bind, pure, Except.pure]; rfl, rfl, ?_⟩
    cases sf <;> simp [csimp_rules, ne31_of hd, ne31_of hn]
    all_goals first | exact effect_dest hd s _ | (rw [Arm.w_of_w_commute (by simp)]; exact effect_dest hd s _)
  | mov sf d n =>
    simp only [bodyInsn, Bool.and_eq_true] at h
    obtain ⟨d, rfl, hd⟩ := regOk_spec h.1
    obtain ⟨n, rfl, hn⟩ := regOk_spec h.2
    refine ⟨_, by simp [csimp_rules, show d ≤ 30 by omega, show n ≤ 30 by omega,
      bind, Except.bind, pure, Except.pure]; rfl, rfl, ?_⟩
    cases sf <;> simp [csimp_rules, ne31_of hd, ne31_of hn]
    all_goals first | exact effect_dest hd s _ | (rw [Arm.w_of_w_commute (by simp)]; exact effect_dest hd s _)
  | _ => simp [bodyInsn] at h

private theorem bodyLine_spec {l : Line} (h : bodyLine l = true) :
    ∃ x, l = .ins x none ∧ bodyInsn x = true := by
  cases l with
  | ins x t => cases t <;> simp_all [bodyLine]
  | _ => simp [bodyLine] at h

private theorem body_hook {x : Insn} (h : bodyInsn x = true) : x.hooked = false := by
  cases x <;> first | rfl | simp [bodyInsn] at h

private theorem body_steps (ctx : Env) (ls : List Line) (s : Arm.ArmState)
    (h : ls.all bodyLine = true) (hal : Arm.CheckSPAlignment s) :
    ∃ t, StepsOk ctx ls s t ∧ spOf t = spOf s ∧ xreg 29 t = xreg 29 s ∧ t.mem = s.mem := by
  induction ls generalizing ctx s with
  | nil => exact ⟨s, rfl, rfl, rfl, rfl⟩
  | cons l ls ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨x, rfl, hx⟩ := bodyLine_spec h.1
    obtain ⟨a, ha, _, hpc, he, hsp, hf, hm⟩ := bodyInsn_sound ctx x hx s hal
    obtain ⟨t, hs, hs', hf', hm'⟩ := ih {ctx with pc := ctx.pc + 4} _ h.2 (align_of_sp hsp hal)
    exact ⟨t, steps_cons ha hpc he (Arm.ProgKeep.exec_inst_program _ _) hs,
      hs'.trans hsp, hf'.trans hf, hm'.trans hm⟩

private def noPatch (ctx : FnCtx) (size : Nat) : Line → Bool
  | .ins x _ => (linePatch? ctx size x).isNone
  | _ => true

/-- The compiler-side admission check: a framed, single straight-line block, whose body keeps
the frame registers and memory. Trailing `ret` and all frame code must remain unpatched. -/
def straightBody? (af : AFunc) (fa : FnAsm) : Option (Lbl × List Line) := do
  let (.label l :: ls) := fa.lines.toList | none
  let p := prologueLines af.saves af.frameSize .off
  let e := epiLines af.saves af.frameSize ++ [.ins .ret]
  let b := (ls.drop p.length).take (ls.length - p.length - e.length)
  if af.frame && b.all bodyLine && (p ++ e).all (noPatch ⟨fa.k, af.slotBase⟩ af.frameSize)
      && decide (ls = p ++ b ++ e) then some (l, b) else none

private theorem straightBody_spec {af : AFunc} {fa : FnAsm} {l : Lbl} {b : List Line}
    (hc : straightBody? af fa = some (l, b)) :
    let p := prologueLines af.saves af.frameSize .off
    let e := epiLines af.saves af.frameSize ++ [.ins .ret]
    af.frame = true ∧ b.all bodyLine = true ∧
      (p ++ e).all (noPatch ⟨fa.k, af.slotBase⟩ af.frameSize) = true ∧
      fa.lines.toList = .label l :: (p ++ b ++ e) := by
  unfold straightBody? at hc
  cases hls : fa.lines.toList with
  | nil => simp [hls] at hc
  | cons ln ls =>
    cases ln <;> simp only [hls] at hc
    all_goals try contradiction
    split at hc
    · rename_i hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨⟨⟨hf, hb⟩, hp⟩, he⟩ := hx
      obtain ⟨rfl, rfl⟩ := Option.some.inj hc
      exact ⟨hf, hb, hp, congrArg (Line.label _ :: ·) he⟩
    · cases hc

private theorem allBody {b : List Line} (hb : b.all bodyLine = true) :
    ∀ ln ∈ b, ∃ x, ln = .ins x none ∧ x.hooked = false := by
  intro ln hln
  obtain ⟨x, rfl, hx⟩ := bodyLine_spec (List.all_eq_true.mp hb ln hln)
  exact ⟨x, rfl, body_hook hx⟩

private theorem prologue_ins (af : AFunc) :
    ∀ ln ∈ prologueLines af.saves af.frameSize .off, ∃ x, ln = .ins x none ∧ x.hooked = false := by
  intro ln hn
  obtain ⟨x, h, hh, _⟩ := prologueLines_ins af.saves af.frameSize ln hn
  exact ⟨x, h, hh⟩

private theorem list_ins_append {a b : List Line}
    (ha : ∀ ln ∈ a, ∃ x, ln = .ins x none ∧ x.hooked = false)
    (hb : ∀ ln ∈ b, ∃ x, ln = .ins x none ∧ x.hooked = false) :
    ∀ ln ∈ a ++ b, ∃ x, ln = .ins x none ∧ x.hooked = false :=
  fun ln hn => (List.mem_append.mp hn).elim (ha ln) (hb ln)

private theorem body_frame_trace {R : RL} (hR : R.Wf) {ra : BitVec 64}
    (hent : AbiEntry R.fb R.base ra R.s0) {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b)) :
    ∃ n, (Arm.r .PC (iterN R.step n R.s0) = ra) ∧
      ∀ k < n, ∃ j x tr, R.L[j]? = some (.ins x tr) ∧
        Arm.r .PC (iterN R.step k R.s0) = R.pcOf j ∧ x.hooked = false ∧
        ((linePatch? R.ctx R.af.frameSize x).isSome = true →
          xreg 29 (iterN R.step k R.s0) = spOf (iterN R.step k R.s0) + BitVec.ofNat 64 R.af.frameSize ∧
          Arm.CheckSPAlignment (iterN R.step k R.s0)) := by
  let p := prologueLines R.af.saves R.af.frameSize .off
  let e := epiLines R.af.saves R.af.frameSize
  let ret : Line := .ins .ret
  obtain ⟨hf, hb, hu, H⟩ := straightBody_spec hc
  change (p ++ (e ++ [ret])).all (noPatch R.ctx R.af.frameSize) = true at hu
  change R.L = .label l :: (p ++ b ++ (e ++ [ret])) at H
  obtain ⟨-, hsz, -, hsv, -, hcb, hsm, hroom, -⟩ := RL.frame_facts hR hf
  have hs : R.af.frameSize < 2 ^ 64 := by have := (spv R.s0).isLt; omega
  have hcb' : clobberBytes R.af.saves ≤ R.af.frameSize := by omega
  have ham : R.af.frameSize % 16 = 0 := by rwa [hsz]
  have hP := prologue_ins R.af
  have hB := allBody hb
  have hE : ∀ ln ∈ e, ∃ x, ln = .ins x none ∧ x.hooked = false := by
    intro ln hn
    obtain ⟨x, h, hh, _⟩ := epiLines_ins R.af.saves R.af.frameSize ln hn
    exact ⟨x, h, hh⟩
  have hPB := list_ins_append hP hB
  have hAll := list_ins_append hPB hE
  have hstart : R.L.drop 1 = p ++ b ++ e ++ [ret] := by simp [H, List.append_assoc]
  have hpro : R.L.drop 1 = p ++ (b ++ e ++ [ret]) := by simpa [List.append_assoc] using hstart
  have henvP : R.envOf (1 + p.length) = {R.envOf 1 with pc := (R.envOf 1).pc + 4 * p.length} :=
    RL.envOf_ins hpro (fun ln hm => let ⟨x, hx, _⟩ := hP ln hm; ⟨x, none, hx⟩)
  have henvPB : R.envOf (1 + (p ++ b).length) =
      {R.envOf 1 with pc := (R.envOf 1).pc + 4 * (p ++ b).length} :=
    RL.envOf_ins (T := e ++ [ret]) (by simpa [List.append_assoc] using hstart)
      (fun ln hm => let ⟨x, hx, _⟩ := hPB ln hm; ⟨x, none, hx⟩)
  have he1 : Arm.r .PC R.s0 = R.pcOf 1 := by
    simp [RL.pcOf, H, lineOffset, Line.size, hent.pc]
  obtain ⟨sP, hp, hsp, hfp, _, _, hrec, _⟩ :=
    prologue_ok_off (R.envOf 1) hs hsv hcb' R.s0 hent.spAligned
  have hal : Arm.CheckSPAlignment sP := by
    rw [checkSP_iff, hsp]
    exact aligned_sub (aligned_sub hent.spAligned (n := 16) (by decide) (by decide)) ham hs
  obtain ⟨hpRun, hpPc, _, _⟩ := iterN_steps hR hpro hP hent.program he1 hent.err hp
  obtain ⟨sB, hbRun, hbSp, _, hbMem⟩ := body_steps (R.envOf (1 + p.length)) b sP hb hal
  have hmid : R.L.drop (1 + p.length) = b ++ e ++ [ret] := by
    rw [← List.drop_drop, hpro]; simp
  have hepiAlign : (spOf sB + BitVec.ofNat 64 (R.af.frameSize - clobberBytes R.af.saves)).toNat % 16 = 0 := by
    have hm := clobberBytes_mod R.af.saves
    rw [hbSp, show R.af.frameSize - clobberBytes R.af.saves =
      16 * ((R.af.frameSize - clobberBytes R.af.saves) / 16) by omega]
    exact aligned_add ((checkSP_iff _).mp hal) _
  obtain ⟨sE, heRun, _, _, heLR, _, _, _⟩ :=
    epilogue_ok (R.envOf (1 + (p ++ b).length)) hs hsv hcb' sB hepiAlign
  have hAllRun : StepsOk (R.envOf 1) (p ++ b ++ e) R.s0 sE := by
    apply StepsOk.append (StepsOk.append hp (henvP ▸ hbRun))
    exact henvPB ▸ heRun
  have hPre := iterN_steps_pc hR hstart hAll hent.program he1 hent.err hAllRun
  have ⟨hErun, hEpc, _, _⟩ := iterN_steps hR hstart hAll hent.program he1 hent.err hAllRun
  let q := (p ++ b ++ e).length
  have hretLine : R.L[1 + q]? = some ret := by
    have h := congrArg (fun ls : List Line => ls[q]?) hstart
    rw [List.getElem?_drop, List.getElem?_append_right (by exact Nat.le_refl q),
      Nat.sub_self] at h
    simpa [Nat.add_comm] using h
  have hSslot : spOf sB + BitVec.ofNat 64 R.af.frameSize = spOf R.s0 - 16#64 := by
    rw [hbSp, hsp]; bv_omega
  have hrestore : xreg 30 sE = ra := by
    rw [heLR, hSslot, show Arm.read_mem_bytes 16 (spOf R.s0 - 16#64) sB =
      Arm.read_mem_bytes 16 (spOf R.s0 - 16#64) sP by simp [Arm.read_mem_bytes, Arm.read_mem, hbMem],
      hrec]
    rw [BitVec.extractLsb'_append_eq_left]
    exact hent.lr
  obtain ⟨a, ha, hep⟩ := armStepX_ins (X := R.X) (H := R.H) hR.layout hR.lm hR.fit hretLine
    rfl (hAllRun.err.2.trans hent.program) hEpc (hAllRun.err.1.trans hent.err)
  obtain ⟨a', ha', hr⟩ := exec_ret (R.envOf (1 + q)) sE
  change Insn.ret.toArmInst (R.envOf (1 + q)) = .ok a at ha
  rw [ha] at ha'; cases ha'
  refine ⟨q + 1, ?_, ?_⟩
  · rw [iterN_one_succ, hErun]
    change Arm.r .PC (ArmStepX R.X R.H R.fa sE) = ra
    rw [hep, hr, Arm.r_of_w_same, hrestore]
  · intro k hk
    have hkd : k ≤ q := by omega
    have hi : k < (p ++ b ++ e ++ [ret]).length := by simp [q] at hk ⊢; omega
    let ln := (p ++ b ++ e ++ [ret])[k]
    have hln : ln ∈ p ++ b ++ e ++ [ret] := List.getElem_mem _
    have hj : R.L[1 + k]? = some ln := by
      rw [H]
      simp only [Nat.add_comm 1, List.getElem?_cons_succ,
        show p ++ b ++ (e ++ [ret]) = p ++ b ++ e ++ [ret] by simp [List.append_assoc]]
      exact List.getElem?_eq_getElem hi
    have hFull := list_ins_append hAll (b := [ret]) (by simp [ret, Insn.hooked])
    obtain ⟨x, eLine, hhook⟩ := hFull ln hln
    rw [eLine] at hj
    refine ⟨1 + k, x, none, hj, hPre k hkd, hhook, ?_⟩
    intro hPatch
    have hn : ∀ u ∈ p ++ (e ++ [ret]), u ≠ ln := by
      intro u hmem heq
      have hv := List.all_eq_true.mp hu u hmem
      rw [heq, eLine] at hv
      simp only [noPatch] at hv
      cases hea : linePatch? R.ctx R.af.frameSize x <;> simp_all
    have hpk : p.length ≤ k := by
      apply Classical.byContradiction
      intro h'
      have hj' : (p ++ b ++ e ++ [ret])[k]? = some ln := List.getElem?_eq_getElem hi
      rw [show p ++ b ++ e ++ [ret] = p ++ (b ++ e ++ [ret]) by simp [List.append_assoc],
        List.getElem?_append_left (by omega)] at hj'
      exact hn ln (List.mem_append.mpr (.inl (List.mem_of_getElem? hj'))) rfl
    have hbk : k - p.length < b.length := by
      apply Classical.byContradiction
      intro h'
      have hj' : (p ++ b ++ e ++ [ret])[k]? = some ln := List.getElem?_eq_getElem hi
      rw [show p ++ b ++ e ++ [ret] = (p ++ b) ++ (e ++ [ret]) by simp [List.append_assoc],
        List.getElem?_append_right (by simp; omega)] at hj'
      exact hn ln (List.mem_append.mpr (.inr (List.mem_of_getElem? hj'))) rfl
    let i := k - p.length
    have htake : (b.take i).all bodyLine = true :=
      List.all_eq_true.mpr fun z hz => List.all_eq_true.mp hb z (List.mem_of_mem_take hz)
    obtain ⟨sI, hStep, hSpI, hFpI, _⟩ := body_steps (R.envOf (1 + p.length)) (b.take i) sP htake hal
    have hmid' : R.L.drop (1 + p.length) = b.take i ++ (b.drop i ++ e ++ [ret]) := by
      simpa [← List.append_assoc, List.take_append_drop] using hmid
    have ⟨hI, _, _, _⟩ := iterN_steps hR hmid' (allBody htake)
      (hp.err.2.trans hent.program) hpPc (hp.err.1.trans hent.err) hStep
    simp only [List.length_take, Nat.min_eq_left (by omega : i ≤ b.length)] at hI
    have hki : k = p.length + i := by omega
    rw [hki, iterN_add, hpRun, hI]
    refine ⟨by rw [hFpI, hSpI, hsp, hfp]; bv_omega, align_of_sp hSpI hal⟩

private theorem straight_lines {R : RL} {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b)) :
    ∀ ln ∈ R.L, ∃ x, ln = .ins x none ∨ ln = .label l := by
  obtain ⟨_, hb, _, hh⟩ := straightBody_spec hc
  let p := prologueLines R.af.saves R.af.frameSize .off
  let e := epiLines R.af.saves R.af.frameSize
  let ret : Line := .ins .ret
  change R.L = .label l :: (p ++ b ++ (e ++ [ret])) at hh
  have he : ∀ ln ∈ e, ∃ x, ln = .ins x none ∧ x.hooked = false := by
    intro ln hn
    obtain ⟨x, h, hh, _⟩ := epiLines_ins R.af.saves R.af.frameSize ln hn
    exact ⟨x, h, hh⟩
  have hs := list_ins_append (list_ins_append (prologue_ins R.af) (allBody hb))
    (list_ins_append he (b := [ret]) (by simp [ret, Insn.hooked]))
  intro ln hm
  rw [hh, List.mem_cons] at hm
  rcases hm with rfl | hm
  · exact ⟨.ret, .inr rfl⟩
  · obtain ⟨x, hx, _⟩ := hs ln hm
    exact ⟨x, .inl hx⟩

private theorem straight_read {R : RL} {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b)) {addr : BitVec 64}
    (h : R.ReadOk addr) : ¬ R.G addr := by
  rcases h with h | ⟨j, t, bs, hln, _⟩ | ⟨j, w, hln, _⟩
  · exact h
  · obtain ⟨_, hl | hl⟩ := straight_lines hc _ (List.mem_of_getElem? hln) <;> cases hl
  · obtain ⟨_, hl | hl⟩ := straight_lines hc _ (List.mem_of_getElem? hln) <;> cases hl

/-- The successful legacy backend's `GoodX` trace supplies errors and reads. The executable
`straightBody?` check alone supplies frame eligibility; no extra machine-run premise about
the frame is needed. The region where loaded images may differ is among the kept bytes. -/
theorem straight_cert {R : RL} (hR : R.Wf) {ra : BitVec 64}
    (hent : AbiEntry R.fb R.base ra R.s0) {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b)) {Z : BitVec 64 → Prop}
    (hZ : ∀ a, Z a → R.G a) {n : Nat}
    (hgood : ∀ i < n, actGoodX R.vc R.rf R.af R.fa R.fb R.base R.s0 R.X R.H R.K R.G R.gv
      (iterN R.step i R.s0)) :
    ∀ i < n, StepCert R.af.slotBase R.af.frameSize R.fa R.lm R.base Z (iterN R.step i R.s0) := by
  obtain ⟨m, hra, ht⟩ := body_frame_trace hR hent hc
  have hnm : n ≤ m := by
    by_cases hle : n ≤ m
    · exact hle
    · obtain ⟨x, ⟨j, tr, hj, hpc⟩, _⟩ := (hgood m (by omega)).line
      obtain ⟨hmod, w, _, hw⟩ := FnAsm.layout_word hR.layout hR.lm hj rfl
      have hi := (Array.getElem?_eq_some_iff.mp hw).1
      change Arm.r .PC (iterN R.step m R.s0) =
        R.base + BitVec.ofNat 64 (lineOffset R.fa.lines.toList j) at hpc
      rw [hra] at hpc
      have hEq : lineOffset R.fa.lines.toList j = 4 * (lineOffset R.fa.lines.toList j / 4) := by omega
      rw [hEq] at hpc
      exact (hent.raOutside _ hi hpc).elim
  intro i hi
  obtain ⟨j, x, tr, hj, hpc, hx, hFrame⟩ := ht i (by omega)
  have hg := hgood i hi
  refine ⟨hg.err, j, x, tr, hj, hpc, hx, ?_, hFrame⟩
  intro a ha p hp k hk hz
  have ha' : x.toArmInst (R.envL j) = .ok a := by rw [RL.envL_eq hR]; exact ha
  exact straight_read hc (hg.reads j x tr hj hpc hx a ha' p hp k hk) (hZ _ hz)

/-- Transfer the production return trace to the actual encoded SP-relative layout, discharging
its stack/frame obligation with the static check. ABI and exterior-memory hypotheses concern
the two loaded states, not a hypothetical execution of the patched machine. -/
theorem straight_return {R : RL} (hR : R.Wf) {ra : BitVec 64}
    (hent : AbiEntry R.fb R.base ra R.s0) {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b)) {Z : BitVec 64 → Prop}
    (hZ : ∀ a, Z a → R.G a) {n : Nat}
    (hgood : ∀ i < n, actGoodX R.vc R.rf R.af R.fa R.fb R.base R.s0 R.X R.H R.K R.G R.gv
      (iterN R.step i R.s0))
    (hret : ArmRet ra R.s0 (iterN R.step n R.s0)) {fa' : FnAsm} {fb' : FnBin} {t : Arm.ArmState}
    (hpatch : patchBinary R.af.slotBase R.af.frameSize R.fa = .ok (fa', fb'))
    (hp : t.program = fb'.program R.base) (hs : SimR Z R.s0 t) :
    ArmRet ra t (iterN (ArmStepX R.X R.H fa') n t) ∧
      SimR Z (iterN R.step n R.s0) (iterN (ArmStepX R.X R.H fa') n t) :=
  simulate_return n hR.layout hpatch hR.lm hR.fit hent.program hp hs
    (straight_cert hR hent hc hZ hgood) hret

/-- Register-level correctness for the actual patched binary. This composes the ordinary
checked allocation/emission theorem with the executable frame check, rather than requesting
a machine-time frame or read assertion from the compiler. The ABI and memory assumptions
describe the legacy and patched images at load time. -/
theorem regLevel_straight {R : RL} (hR : R.Wf) {ra : BitVec 64}
    (hent : AbiEntry R.fb R.base ra R.s0) {l : Lbl} {b : List Line}
    (hc : straightBody? R.af R.fa = some (l, b))
    (hcov : FormsCovered R.ctx R.vc)
    (hC : CalleeOkG R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.CallSite R.gv)
    (hCT : R.vc.hasTryCall = true →
      CalleeTryOkG R.F R.K R.G R.s0 (CallAt R.fa R.base) R.X R.H R.vc.TrySite R.gv)
    (hTls : R.vc.hasTls = true → TlsOk R.F R.K R.X R.H)
    {w₀ : Arm.ArmState} (hbe : BodyEntryW R.F R.vc.EntryArg R.af R.s0 w₀)
    {fa' : FnAsm} {fb' : FnBin} {t : Arm.ArmState} {Z : BitVec 64 → Prop}
    (hpatch : patchBinary R.af.slotBase R.af.frameSize R.fa = .ok (fa', fb'))
    (hp : t.program = fb'.program R.base) (hs : SimR Z R.s0 t)
    (hZ : ∀ a, Z a → R.G a) :
    ∃ ρ₀ : Nat → CV,
    (∀ us vals w, VReturns R.vc R.valueSem ρ₀ w₀ us vals w →
      ∃ n, ArmRet ra t (runX (ArmStepX R.X R.H fa') n t) ∧
        (∀ (j : Nat) v p x, us[j]? = some (v, p) → vals[j]? = some x →
          regVal (runX (ArmStepX R.X R.H fa') n t) p = x) ∧
        ∀ a, ¬ R.F a → (runX (ArmStepX R.X R.H fa') n t).mem a = w.mem a) ∧
    ∀ c, ¬ VTraps R.vc R.valueSem ρ₀ w₀ c := by
  obtain ⟨_, _, a0, hcheck, hok⟩ := hR.check
  have hfr := (straightBody_spec hc).1
  obtain ⟨m₀, hRun, hTrap⟩ := regLevelCorrect_world_atX_value hcheck hok hR.alloc
    (noLeaf_of_lowerRFunc (hR.alloc.lowerRFunc_of_frame hfr)) hR.emit hR.layout hcov
    hent.toCall hR.stack hR.gfree hC hCT hTls hbe (entryRho a0) (Inv_entryRho ckeep hok)
  refine ⟨entryRho a0 m₀, ?_, ?_⟩
  · intro us vals w hr
    obtain ⟨n, ⟨ha, hv, hm, _⟩, hgood⟩ := hRun us vals w hr
    simp only [runX_eq] at ha hv hm hgood
    obtain ⟨hret, hsim⟩ := straight_return hR hent hc hZ hgood ha hpatch hp hs
    refine ⟨n, by simpa only [runX_eq] using hret, ?_, ?_⟩
    · intro j v p x hj hx
      rw [runX_eq]
      have he := hv j v p x hj hx
      cases p <;> simpa [regVal, hsim.1, RL.step] using he
    · intro a ha
      rw [runX_eq]
      exact (hsim.2 a (fun hz => ha (.inr (hZ a hz)))).trans (hm a ha)
  · intro c h
    obtain ⟨n, ht, _⟩ := hTrap c h
    obtain ⟨trap, hm, _, _⟩ := ht.site
    obtain ⟨j, x, hl, _⟩ := (FnAsm.layout_traps hR.layout).2 trap |>.mp hm
    obtain ⟨_, h | h⟩ := straight_lines hc _ (List.mem_of_getElem? hl) <;> cases h

end Backend.IncomingArgSp
