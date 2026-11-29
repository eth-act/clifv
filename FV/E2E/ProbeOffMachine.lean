import FV.Arm.ProgramKeep
import FV.E2E.RegLevelFrame
import FV.Backend.Proof.RegallocMemAddr

/-!
# Actual no-probe assembly for a straight-line framed leaf (#1027)

The proof fetches the ordinary encoder's output. It runs the no-probe prologue, then a
certified read-only body, then restores the frame record and returns. It does not run or
interpret a probe-enabled surrogate.
-/

namespace Backend.ProbeOff
open Backend.Proof E2E

/-- The list of lines of a framed leaf, excluding labels. -/
def leafLines (size : Nat) (body : List Line) : List Line :=
  prologueLines [] size .off ++ body ++ epiLines [] size ++ [.ins .ret]

private theorem run_eq (f : Arm.ArmState → Arm.ArmState) :
    ∀ (n : Nat) (s : Arm.ArmState), runX f n s = iterN f n s
  | 0, _ => rfl
  | n + 1, s => run_eq f n (f s)

/-- The optional artifact uses the ordinary emitter and encoder; only probing is switched off. -/
def emit (k : Nat) (af : AFunc) : Except String (FnAsm × FnBin) := do
  let fa ← emitFunc k { af with probes := false }
  return (fa, ← fa.layout)

/-- The actual decoded straight-line body touches no callee-saved register or data memory. -/
def ReadOnlyBody (before after : Arm.ArmState) : Prop :=
  spOf after = spOf before ∧ after.mem = before.mem ∧
  ∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR 16#5 → Arm.r f after = Arm.r f before

/-- Execute the actual framed artifact. The body may change memory away from the frame record;
the epilogue restores the ABI and preserves that change. -/
theorem leaf_run_effect {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {size : Nat} {l : Lbl} {body : List Line}
    {post : Arm.ArmState → BitVec 64} {postMem : Arm.ArmState → BitVec 64 → BitVec 8}
    (hl : fa.layout = .ok fb) (hshape : fa.lines.toList = .label l :: leafLines size body)
    (hent : AbiEntry fb base ra s) (hroom : size + 16 ≤ (spOf s).toNat) (hal : size % 16 = 0)
    (hBodyLines : ∀ ln ∈ body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false)
    (hBody : ∀ env u, Arm.CheckSPAlignment u →
      spOf u = spOf s - 16#64 - BitVec.ofNat 64 size →
      ∃ v, StepsOk env body u v ∧ spOf v = spOf u ∧
        (∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR 16#5 → Arm.r f v = Arm.r f u) ∧
        (∀ j < 16, v.mem (spOf s - 16#64 + BitVec.ofNat 64 j) =
          u.mem (spOf s - 16#64 + BitVec.ofNat 64 j)) ∧
        xreg 0 v = post u ∧ v.mem = postMem u) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧
      ∃ u, spOf u = spOf s - 16#64 - BitVec.ofNat 64 size ∧ xreg 0 u = xreg 0 s ∧
        (∀ a, (∀ j < 16, a ≠ spOf s - 16#64 + BitVec.ofNat 64 j) → u.mem a = s.mem a) ∧
        xreg 0 (runX (ArmStepX X H fa) n s) = post u ∧
        (runX (ArmStepX X H fa) n s).mem = postMem u := by
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets hl
  have hfit : 4 * fb.words.size ≤ 2 ^ 64 := by have := hent.fits; omega
  have hs : size < 2 ^ 64 := by have := (spOf s).isLt; omega
  have hsv : SavesOk [] := by simp [SavesOk]
  have hcb : clobberBytes [] ≤ size := by simp [clobberBytes, pushBytes, savesInt, savesFloat]
  let p := prologueLines [] size .off
  let e := epiLines [] size
  let pre := p ++ body ++ e
  let env : Env := ⟨0, (lm[·]?)⟩
  change fa.lines.toList = .label l :: (pre ++ [.ins .ret]) at hshape
  obtain ⟨u, hp, hsp, _, huFields, huMem, huPair, _⟩ := prologue_ok_off env hs hsv hcb s hent.spAligned
  have huAlign : Arm.CheckSPAlignment u := by
    rw [checkSP_iff, hsp]
    exact aligned_sub (aligned_sub hent.spAligned (n := 16) (by decide) (by decide)) hal hs
  obtain ⟨v, hb, hvSp, hvFields, hvRecord, hvOut, hvMem⟩ := hBody
    {env with pc := env.pc + 4 * p.length} u huAlign hsp
  have hEAlign : (spOf v + BitVec.ofNat 64 (size - clobberBytes [])).toNat % 16 = 0 := by
    have he : clobberBytes [] = 0 := rfl
    rw [he, Nat.sub_zero, hvSp, hsp, show ∀ t z : BitVec 64, t - z + z = t by intro; bv_omega]
    exact aligned_sub hent.spAligned (n := 16) (by decide) (by decide)
  obtain ⟨w, he, hwSp, hwFp, hwLr, hwFields, hwMem, _⟩ := epilogue_ok
    {env with pc := env.pc + 4 * (p ++ body).length} hs hsv hcb v hEAlign
  have hAll : StepsOk env pre s w := StepsOk.append (StepsOk.append hp hb) he
  have hAt : ∀ k ln, pre[k]? = some ln → fa.lines.toList[1 + k]? = some ln := by
    intro k ln hk
    rw [hshape, Nat.add_comm 1, List.getElem?_cons_succ,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hk).1]
    exact hk
  have hIns : ∀ ln ∈ pre, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
    intro ln hln
    simp only [pre, List.mem_append] at hln
    rcases hln with (h | h) | h
    · obtain ⟨i, hi, hh, _⟩ := prologueLines_ins [] size ln h; exact ⟨i, none, hi, hh⟩
    · exact hBodyLines ln h
    · obtain ⟨i, hi, hh, _⟩ := epiLines_ins [] size ln h; exact ⟨i, none, hi, hh⟩
  have hHook : ∀ i tr, Line.ins i tr ∈ pre → i.hooked = false := by
    intro i tr hi
    obtain ⟨x, tx, he, hhook⟩ := hIns _ hi
    cases he
    exact hhook
  have hStartOff : lineOffset fa.lines.toList 1 = 0 := by simp [hshape, lineOffset, Line.size]
  have hRun : iterN (ArmStepX X H fa) pre.length s = w := by
    exact iterN_execLines hl hm hfit pre 1 s w hAt hHook hent.program
      (by rw [hStartOff]; simpa using hent.pc) hent.err
      (by rw [hStartOff]; exact stepsOk_interOk hAll hent.err)
      (by rw [hStartOff]; exact hAll.exec)
  have hEndOff : lineOffset fa.lines.toList (1 + pre.length) = 4 * pre.length := by
    have hDrop : fa.lines.toList.drop 1 = pre ++ [.ins .ret] := by simp [hshape]
    rw [lineOffset_drop_ins hDrop (fun ln hm => let ⟨i, tr, hi, _⟩ := hIns ln hm; ⟨i, tr, hi⟩), hStartOff, Nat.zero_add]
  have hRetPc : Arm.r .PC w = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (1 + pre.length)) := by
    rw [hAll.pc, hent.pc, hEndOff]
  have hRetLn : fa.lines.toList[1 + pre.length]? = some (.ins .ret) := by
    rw [hshape, Nat.add_comm 1, List.getElem?_cons_succ,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  let envR : Env := ⟨lineOffset fa.lines.toList (1 + pre.length), (lm[·]?)⟩
  obtain ⟨a, ha, hstep⟩ := armStepX_ins (X := X) (H := H) hl hm hfit hRetLn rfl
    (hAll.err.2.trans hent.program) hRetPc (hAll.err.1.trans hent.err)
  obtain ⟨a', ha', hexe⟩ := exec_ret envR w
  change Insn.ret.toArmInst envR = .ok a at ha
  rw [ha] at ha'; cases ha'
  have hfinal : runX (ArmStepX X H fa) (pre.length + 1) s = Arm.w .PC (xreg 30 w) w := by
    rw [run_eq, iterN_one_succ, hRun, hstep, hexe]
  have hRestore : Arm.read_mem_bytes 16 (spOf v + BitVec.ofNat 64 size) v = xreg 30 s ++ xreg 29 s := by
    rw [hvSp, hsp, show ∀ t z : BitVec 64, t - z + z = t by intro; bv_omega]
    exact (read_mem_bytes_congr 16 _ (fun j hj => hvRecord j hj)).trans huPair
  have hw0 : xreg 0 w = xreg 0 v := hwFields _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp)
  have hkFields : ∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR 29#5 → f ≠ .GPR 30#5 →
      f ≠ .GPR 31#5 → f ≠ .GPR 16#5 → f ≠ .GPR 17#5 → Arm.r f w = Arm.r f s := by
    intro f hpc h0 h29 h30 h31 h16 h17
    exact (hwFields f hpc h29 h30 h31 h16 (by simp)).trans
      ((hvFields f hpc h0 h16).trans (huFields f hpc h29 h31 h16 h17))
  refine ⟨pre.length + 1, ?_, ⟨u, hsp, huFields _ (by decide) (by decide) (by decide)
    (by decide) (by decide), fun a h => huMem a h, ?_, ?_⟩⟩
  · rw [hfinal]
    refine ⟨by rw [Arm.r_of_w_same, hwLr, hRestore, BitVec.extractLsb'_append_eq_left]; exact hent.lr,
      by rw [Arm.r_of_w_different (by decide)]; exact hAll.err.1.trans hent.err, ?_, ?_, ?_⟩
    · change Arm.r (.GPR 31#5) (Arm.w .PC _ w) = spOf s
      rw [Arm.r_of_w_different (by decide)]
      change spOf w = spOf s
      rw [hwSp, hvSp, hsp]; bv_omega
    · intro n hn
      simp only [xreg, Arm.r_of_w_different (by simp : Arm.StateField.GPR (BitVec.ofNat 5 n) ≠ .PC)]
      simp only [calleeSavedX, List.mem_map, List.mem_range] at hn
      obtain ⟨i, hi, rfl⟩ := hn
      by_cases heq : i = 10
      · subst i
        change xreg 29 w = xreg 29 s
        rw [hwFp, hRestore, BitVec.extractLsb'_append_eq_right]
      · have hn : 19 + i < 32 := by omega
        have hne : ∀ k : Nat, k < 32 → 19 + i ≠ k →
            Arm.StateField.GPR (rnum (19 + i)) ≠ .GPR (rnum k) :=
          fun k hk hd e => rnum_ne hn hk hd (Arm.StateField.GPR.inj e)
        exact hkFields _ (by simp) (hne 0 (by decide) (by omega)) (hne 29 (by decide) (by omega))
          (hne 30 (by decide) (by omega)) (hne 31 (by decide) (by omega)) (hne 16 (by decide) (by omega))
          (hne 17 (by decide) (by omega))
    · intro n h8 h16
      rw [Arm.r_of_w_different (by simp), hkFields] <;> simp
  · rw [hfinal]
    simpa [xreg, Arm.r_of_w_different] using hw0.trans hvOut
  · rw [hfinal, Arm.ArmState.mem_w_eq_mem, hwMem, hvMem]

/-- Read-only specialization: the body and epilogue preserve all bytes outside the frame record. -/
theorem leaf_run {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {size : Nat} {l : Lbl} {body : List Line}
    {post : Arm.ArmState → BitVec 64}
    (hl : fa.layout = .ok fb) (hshape : fa.lines.toList = .label l :: leafLines size body)
    (hent : AbiEntry fb base ra s) (hroom : size + 16 ≤ (spOf s).toNat) (hal : size % 16 = 0)
    (hBodyLines : ∀ ln ∈ body, ∃ i tr, ln = .ins i tr ∧ i.hooked = false)
    (hBody : ∀ env u, Arm.CheckSPAlignment u →
      ∃ v, StepsOk env body u v ∧ ReadOnlyBody u v ∧ xreg 0 v = post u) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧
      (∃ u, spOf u = spOf s - 16#64 - BitVec.ofNat 64 size ∧
        (∀ a, (∀ j < 16, a ≠ spOf s - 16#64 + BitVec.ofNat 64 j) → u.mem a = s.mem a) ∧
        xreg 0 (runX (ArmStepX X H fa) n s) = post u) ∧
      ∀ a, (∀ j < 16, a ≠ spOf s - 16#64 + BitVec.ofNat 64 j) →
        (runX (ArmStepX X H fa) n s).mem a = s.mem a := by
  obtain ⟨n, hr, u, hsp, _, hm, hx, hf⟩ := leaf_run_effect (X := X) (H := H) (post := post)
    (postMem := (·.mem)) hl hshape hent hroom hal hBodyLines fun env u hAlign _ => by
      obtain ⟨v, he, ⟨hs, hm, hf⟩, hx⟩ := hBody env u hAlign
      exact ⟨v, he, hs, hf, fun _ _ => congrFun hm _, hx, hm⟩
  exact ⟨n, hr, ⟨u, hsp, hm, hx⟩, fun a ha => (congrFun hf a).trans (hm _ ha)⟩

/-- A one-word leaf body that returns the start of its stack slots. -/
def addrBody : List Line := [.ins (.mov true (.x 0) .sp)]

private theorem address_body (env : Env) (s : Arm.ArmState) :
    ∃ v, StepsOk env addrBody s v ∧ ReadOnlyBody s v ∧ xreg 0 v = spOf s := by
  have he := exec_mov_sp env (d := 0) (by decide) s
  simp only [addrBody, execLines] at he ⊢
  split at he
  · rename_i a ha
    split at he
    · rename_i hp
      have e := Option.some.inj he
      refine ⟨Arm.exec_inst a s, steps_cons ha hp ?_ (Arm.ProgKeep.exec_inst_program _ _) rfl, ?_, ?_⟩
      · simp [e, Arm.r_of_w_different]
      · refine ⟨?_, ?_, fun f hp hr _ => ?_⟩
        · simp [e, spOf, Arm.r_of_w_different]
        · simp [e, Arm.ArmState.mem_w_eq_mem]
        · rw [e, Arm.r_of_w_different hr, Arm.r_of_w_different hp]
      · simp [e, xreg, spOf, Arm.r_of_w_same]
    · contradiction
  · contradiction

/-- Actual machine code of a probe-disabled stack-address leaf returns its body SP. -/
theorem addr_run {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {size : Nat} {l : Lbl}
    (hl : fa.layout = .ok fb) (hshape : fa.lines.toList = .label l :: leafLines size addrBody)
    (hent : AbiEntry fb base ra s) (hroom : size + 16 ≤ (spOf s).toNat) (hal : size % 16 = 0) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧
      xreg 0 (runX (ArmStepX X H fa) n s) = spOf s - 16#64 - BitVec.ofNat 64 size ∧
      ∀ a, (∀ j < 16, a ≠ spOf s - 16#64 + BitVec.ofNat 64 j) →
        (runX (ArmStepX X H fa) n s).mem a = s.mem a := by
  obtain ⟨n, hret, ⟨u, hsp, _, hx⟩, hm⟩ := leaf_run (post := spOf) (X := X) (H := H)
    hl hshape hent hroom hal (by simp [addrBody, Insn.hooked]) (fun env u _ => address_body env u)
  exact ⟨n, hret, hx.trans hsp, hm⟩

end Backend.ProbeOff
