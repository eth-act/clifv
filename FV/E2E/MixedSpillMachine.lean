import FV.E2E.MixedSpillBody

namespace E2E.MixedSpill
open Backend Backend.Proof

/-- The activation's private bytes, including the frame record and callee saves. -/
def PrivateFrame (size : Nat) (s : Arm.ArmState) (a : BitVec 64) : Prop :=
  (spOf s).toNat - 16 - size ≤ a.toNat ∧ a.toNat < (spOf s).toNat

private def savedGpr : Reg → Bool
  | .x n => decide (19 ≤ n ∧ n < 29)
  | _ => false

private theorem savedGpr_ok {r : Reg} (h : savedGpr r = true) :
    ∃ n, r = .x n ∧ 19 ≤ n ∧ n < 29 := by
  cases r <;> simp [savedGpr] at h ⊢
  exact h

private def leafLines (saves : List Reg) (size : Nat) (body : List Line) : List Line :=
  prologueLines saves size .off ++ body ++ epiLines saves size ++ [.ins .ret]

/-- Recover the prologue's save register list in restore order. The full frame sequence is
subsequently checked against the standard emitter, including both directions of writeback. -/
private def leadingSaves : List Line → List Reg → List Reg × List Line
  | .ins (.stp (.x a) (.x b) (.spPreIndexed (-16))) none :: ls, rs =>
    leadingSaves ls (.x a :: .x b :: rs)
  | .ins (.store .store64 (.x a) (.spPreIndexed (-16))) none :: ls, rs =>
    leadingSaves ls (.x a :: rs)
  | ls, rs => (rs, ls)

-- Only used to recover a candidate size; the checker still compares the entire standard frame.
private def registerAdj (r : Nat) (v : BitVec 64) : List Line → Option Nat
  | .ins (i@(.movk _ (.x d) _)) none :: ls =>
    if d = r then registerAdj r (LoadConstant.lcVal i v) ls else none
  | .ins (.aluRRRExtend .sub true .sp .sp (.x d) .uxtx) none :: _ =>
    if d = r then some v.toNat else none
  | _ => none

private def localSize : List Line → Nat
  | .ins (.aluImm12 .sub true .sp .sp i) none :: _ => i.value
  | .ins (i@(.movWide _ _ (.x r) _)) none :: ls
  | .ins (i@(.logicImm .orr true (.x r) .xzr _)) none :: ls =>
    (registerAdj r (LoadConstant.lcVal i 0) ls).getD 0
  | _ => 0

structure Machine (fa : FnAsm) where
  result : BitVec 64
  size : Nat
  bin : FnBin
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []
  saves : List Reg
  saveRegs : saves.all savedGpr = true
  savesOk : SavesOk saves
  clobberFits : clobberBytes saves ≤ size
  aligned : size % 16 = 0
  label : Lbl
  ops : List (Op saves (size - clobberBytes saves))
  lines : fa.lines.toList = .label label :: leafLines saves size (ops.map Op.line)
  finalModel : Model
  scanned : Model.init.scan ops = some finalModel
  returnsArg : finalModel.get 0 = some .arg
  returnsConst : finalModel.get 1 = some (.const result)

/-- Check the original emitted artifact, not a program reconstructed from the expected result. -/
def checkMachine (fa : FnAsm) : Option (Machine fa) := do
  let lines := fa.lines.toList
  let .label l :: ls := lines | none
  let (saves, afterPush) := leadingSaves (ls.drop 2) []
  let size := localSize afterPush + clobberBytes saves
  let p := prologueLines saves size .off
  let e := epiLines saves size
  let ops ← ((ls.drop p.length).take (ls.length - p.length - e.length - 1)).mapM
    (parseOp saves (size - clobberBytes saves))
  let ⟨m, hscan⟩ ← (Model.init.scan ops).attach
  let .const result ← m.get 1 | none
  if hs : saves.all savedGpr = true ∧ saves.Nodup ∧ size % 16 = 0 ∧
      lines = .label l :: leafLines saves size (ops.map Op.line) ∧
      m.get 0 = some .arg ∧ m.get 1 = some (.const result) then
    match hl : fa.layout with
    | .ok bin =>
      if ht : bin.relocs = [] ∧ bin.traps = [] then
        some ⟨result, size, bin, hl, ht.1, ht.2, saves, hs.1, ⟨fun r hr => by
          obtain ⟨n, rfl, hlo, hhi⟩ := savedGpr_ok (List.all_eq_true.mp hs.1 r hr)
          simp only [calleeSaved, List.mem_append, List.mem_map, List.mem_range]
          exact .inl ⟨n - 19, by omega, by congr 1; omega⟩, hs.2.1⟩,
          by omega, hs.2.2.1, l, ops, hs.2.2.2.1, m, hscan, hs.2.2.2.2.1,
          hs.2.2.2.2.2⟩
      else none
    | .error _ => none
  else none

private theorem Machine.saved {fa : FnAsm} (q : Machine fa) {r : Reg} (h : r ∈ q.saves) :
    ∃ n, r = .x n ∧ 19 ≤ n ∧ n < 29 :=
  savedGpr_ok (List.all_eq_true.mp q.saveRegs r h)

private theorem Machine.notField {fa : FnAsm} (q : Machine fa) (f : Arm.StateField)
    (hf : ∀ n, 19 ≤ n → n < 29 → f ≠ .GPR (rnum n)) :
    ∀ r ∈ q.saves, r.field ≠ some f := by
  intro r hr h
  obtain ⟨n, rfl, h₁, h₂⟩ := q.saved hr
  exact hf n h₁ h₂ (Option.some.inj h).symm

private theorem reg_ne {a b : Nat} (ha : a < 32) (hb : b < 32) (h : a ≠ b) :
    Arm.StateField.GPR (rnum a) ≠ .GPR (rnum b) := fun e => rnum_ne ha hb h (Arm.StateField.GPR.inj e)

private theorem subNat {sp : BitVec 64} {n : Nat} (hn : n ≤ sp.toNat) :
    (sp - BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have hn' : n < 2^64 := Nat.lt_of_le_of_lt hn sp.isLt
  have e : (BitVec.ofNat 64 n).toNat = n := by simp [Nat.mod_eq_of_lt hn']
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, e]; exact hn), e]

private theorem addNat {sp : BitVec 64} {n : Nat} (hn : sp.toNat + n < 2^64) :
    (sp + BitVec.ofNat 64 n).toNat = sp.toNat + n := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.mod_eq_of_lt hn]

private theorem run_eq_iter (f : Arm.ArmState → Arm.ArmState) :
    ∀ (n : Nat) (s : Arm.ArmState), runX f n s = iterN f n s
  | 0, _ => rfl
  | n + 1, s => run_eq_iter f n (f s)

private theorem sub_add64 (a b : BitVec 64) : a - b + b = a := by bv_omega
private theorem save_base64 (a b : BitVec 64) : a - (16#64 + b) + b = a - 16#64 := by bv_omega
private theorem frame_sp64 (a b : BitVec 64) : a - 16#64 - b + b + 16#64 = a := by bv_omega

/-- The actual layout runs to an ordinary AAPCS return, with the original input in x0 and the
computed constant in x1. All writes are within the activation's private frame. -/
theorem Machine.run {fa : FnAsm} (q : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (hent : AbiEntry q.bin base ra s)
    (hroom : q.size + 16 ≤ (spOf s).toNat) :
    ∃ n, let t := runX (ArmStepX X H fa) n s
      ArmRet ra s t ∧ xreg 0 t = xreg 0 s ∧ xreg 1 t = q.result ∧
      (∀ a, ¬ PrivateFrame q.size s a → t.mem a = s.mem a) := by
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets q.layout
  have hfit : 4 * q.bin.words.size ≤ 2 ^ 64 := by have := hent.fits; omega
  have hmax := (spOf s).isLt
  have hs : q.size < 2 ^ 64 := by omega
  let cb := clobberBytes q.saves
  let loc := q.size - cb
  let p := prologueLines q.saves q.size .off
  let body := q.ops.map Op.line
  let e := epiLines q.saves q.size
  let pre := p ++ body ++ e
  let env : Env := ⟨0, (lm[·]?)⟩
  have hcb : cb ≤ q.size := q.clobberFits
  have hbase₀ : 16 + cb ≤ (spOf s).toNat := by omega
  let top := spOf s - BitVec.ofNat 64 (16 + cb)
  have htop : top.toNat = (spOf s).toNat - (16 + cb) := subNat hbase₀
  have hshape : fa.lines.toList = .label q.label :: (pre ++ [.ins .ret]) := q.lines
  obtain ⟨u, hp, hsp, _, hfields, hum, huPair, huSaved⟩ :=
    prologue_ok_off env hs q.savesOk hcb s hent.spAligned
  have huNat : (spOf u).toNat = (spOf s).toNat - 16 - q.size := by
    have h16 := subNat (sp := spOf s) (n := 16) (by omega)
    rw [hsp, subNat (by rw [h16]; omega), h16]
  have huAlign : Arm.CheckSPAlignment u := by
    rw [checkSP_iff, hsp]
    exact aligned_sub (aligned_sub hent.spAligned (n := 16) (by decide) (by decide)) q.aligned hs
  obtain ⟨v, hb, hv, hv0, hv1⟩ := body_run q.scanned q.returnsArg q.returnsConst
    {env with pc := env.pc + 4 * p.length} u huAlign (by rw [huNat]; omega)
  have hvBase : spOf v + BitVec.ofNat 64 loc = top := by
    apply BitVec.eq_of_toNat_eq
    rw [hv.sp, addNat (by rw [huNat]; omega), huNat, htop]
    omega
  have topAlign : top.toNat % 16 = 0 := by
    apply aligned_sub hent.spAligned (n := 16 + cb) _ (by omega)
    have := clobberBytes_mod q.saves
    omega
  have hEAlign : (spOf v + BitVec.ofNat 64 loc).toNat % 16 = 0 := by rw [hvBase]; exact topAlign
  obtain ⟨w, he, hwSp, hwFp, hwLr, hwFields, hwMem, hwSaved⟩ := epilogue_ok
    {env with pc := env.pc + 4 * (p ++ body).length} hs q.savesOk hcb v hEAlign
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
    · obtain ⟨i, hi, hh, _⟩ := prologueLines_ins q.saves q.size ln h
      exact ⟨i, none, hi, hh⟩
    · obtain ⟨op, _, rfl⟩ := List.mem_map.mp h
      exact ⟨op.insn, none, rfl, op.isPlain⟩
    · obtain ⟨i, hi, hh, _⟩ := epiLines_ins q.saves q.size ln h
      exact ⟨i, none, hi, hh⟩
  have hHook : ∀ i tr, Line.ins i tr ∈ pre → i.hooked = false := by
    intro i tr hi
    obtain ⟨x, tx, he, hhook⟩ := hIns _ hi
    cases he
    exact hhook
  have hStartOff : lineOffset fa.lines.toList 1 = 0 := by simp [hshape, lineOffset, Line.size]
  have hRun : iterN (ArmStepX X H fa) pre.length s = w := by
    exact iterN_execLines q.layout hm hfit pre 1 s w hAt hHook hent.program
      (by rw [hStartOff]; simpa using hent.pc) hent.err
      (by rw [hStartOff]; exact stepsOk_interOk hAll hent.err)
      (by rw [hStartOff]; exact hAll.exec)
  have hEndOff : lineOffset fa.lines.toList (1 + pre.length) = 4 * pre.length := by
    have hDrop : fa.lines.toList.drop 1 = pre ++ [.ins .ret] := by simp [hshape]
    rw [lineOffset_drop_ins hDrop (fun ln hm => let ⟨i, tr, hi, _⟩ := hIns ln hm; ⟨i, tr, hi⟩),
      hStartOff, Nat.zero_add]
  have hRetPc : Arm.r .PC w = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (1 + pre.length)) := by
    rw [hAll.pc, hent.pc, hEndOff]
  have hRetLn : fa.lines.toList[1 + pre.length]? = some (.ins .ret) := by
    rw [hshape, Nat.add_comm 1, List.getElem?_cons_succ,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  let envR : Env := ⟨lineOffset fa.lines.toList (1 + pre.length), (lm[·]?)⟩
  obtain ⟨a, ha, hstep⟩ := armStepX_ins (X := X) (H := H) q.layout hm hfit hRetLn rfl
    (hAll.err.2.trans hent.program) hRetPc (hAll.err.1.trans hent.err)
  obtain ⟨a', ha', hexe⟩ := exec_ret envR w
  change Insn.ret.toArmInst envR = .ok a at ha
  rw [ha] at ha'; cases ha'
  have hfinal : runX (ArmStepX X H fa) (pre.length + 1) s = Arm.w .PC (xreg 30 w) w := by
    rw [run_eq_iter, iterN_one_succ, hRun, hstep, hexe]
  have hTopKeep : ∀ k < cb + 16, v.mem (top + BitVec.ofNat 64 k) = u.mem (top + BitVec.ofNat 64 k) := by
    intro k hk
    apply hv.mem
    rw [huNat, addNat (by rw [htop]; omega), htop]
    omega
  have htopFP : top + BitVec.ofNat 64 cb = spOf s - 16#64 := by
    dsimp [top]
    rw [BitVec.ofNat_add]
    exact save_base64 _ _
  have hFPAddr : spOf v + BitVec.ofNat 64 q.size = spOf s - 16#64 := by
    rw [hv.sp, hsp]
    exact sub_add64 _ _
  have hPair : Arm.read_mem_bytes 16 (spOf v + BitVec.ofNat 64 q.size) v = xreg 30 s ++ xreg 29 s := by
    rw [hFPAddr, ← htopFP, read_sub hTopKeep (n := 16) (o := cb) (by omega), htopFP]
    exact huPair
  have hRestored : ∀ n, .x n ∈ q.saves → xreg n w = xreg n s := by
    intro n hn
    have hh := hwSaved (.x n) hn
    have hbound : clobberOff q.saves (.x n) + 8 ≤ cb := clobberOff_le q.savesOk hn
    have hread : Arm.read_mem_bytes 8 (top + BitVec.ofNat 64 (clobberOff q.saves (.x n))) u =
        slotVal s (.x n) := huSaved (.x n) hn
    rw [hvBase, read_sub hTopKeep (by omega : clobberOff q.saves (.x n) + 8 ≤ cb + 16), hread] at hh
    exact hh
  have hOut (n : Nat) (hn : n < 2) : xreg n w = xreg n v :=
    hwFields _ (by simp) (reg_ne (by omega) (by decide) (by omega))
      (reg_ne (by omega) (by decide) (by omega)) (reg_ne (by omega) (by decide) (by omega))
      (reg_ne (by omega) (by decide) (by omega))
      (q.notField _ fun k hk hk' => reg_ne (by omega) (by omega) (by omega))
  refine ⟨pre.length + 1, ?_⟩
  rw [hfinal]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [Arm.r_of_w_same, hwLr, hPair, BitVec.extractLsb'_append_eq_left]
    exact hent.lr
  · rw [Arm.r_of_w_different (by decide)]
    exact hAll.err.1.trans hent.err
  · change spOf (Arm.w .PC _ w) = spOf s
    rw [show spOf (Arm.w .PC (xreg 30 w) w) = spOf w from Arm.r_of_w_different (by decide), hwSp, hv.sp, hsp]
    exact frame_sp64 _ _
  · intro n hn
    change Arm.r (.GPR (rnum n)) (Arm.w .PC _ w) = _
    rw [Arm.r_of_w_different (by simp)]
    change xreg n w = _
    simp only [calleeSavedX, List.mem_map, List.mem_range] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    by_cases h29 : i = 10
    · subst i
      change xreg 29 w = xreg 29 s
      rw [hwFp, hPair, BitVec.extractLsb'_append_eq_right]
    · by_cases hSaved : .x (19 + i) ∈ q.saves
      · exact hRestored _ hSaved
      · have fieldNe : ∀ j, j < 32 → 19 + i ≠ j →
            Arm.StateField.GPR (rnum (19 + i)) ≠ .GPR (rnum j) :=
          fun _ hj hne => reg_ne (by omega) hj hne
        have noField : ∀ r ∈ q.saves, r.field ≠ some (.GPR (rnum (19 + i))) := by
          intro r hr he
          obtain ⟨n, rfl, h₁, h₂⟩ := q.saved hr
          exact fieldNe n (by omega) (fun eq => hSaved (eq ▸ hr)) (Option.some.inj he).symm
        exact (hwFields _ (by simp) (fieldNe 29 (by decide) (by omega)) (fieldNe 30 (by decide) (by omega))
          (fieldNe 31 (by decide) (by omega)) (fieldNe 16 (by decide) (by omega)) noField).trans
          ((hv.gpr _ (by omega) (by omega) hSaved).trans
            (hfields _ (by simp) (fieldNe 29 (by decide) (by omega)) (fieldNe 31 (by decide) (by omega))
              (fieldNe 16 (by decide) (by omega)) (fieldNe 17 (by decide) (by omega))))
  · intro n _ _
    let f := Arm.StateField.SFP (BitVec.ofNat 5 n)
    have hfin : Arm.r f w = Arm.r f v := hwFields f (by simp [f]) (by simp [f]) (by simp [f])
      (by simp [f]) (by simp [f]) (q.notField f (fun _ _ _ => by simp [f]))
    have hbeg : Arm.r f u = Arm.r f s := hfields f (by simp [f]) (by simp [f]) (by simp [f])
      (by simp [f]) (by simp [f])
    change (Arm.r f (Arm.w .PC _ w)).setWidth 64 = _
    rw [Arm.r_of_w_different (by simp [f]), hfin, hv.simd, hbeg]
  · rw [show xreg 0 (Arm.w .PC (xreg 30 w) w) = xreg 0 w from Arm.r_of_w_different (by decide),
      hOut 0 (by decide), hv0]
    exact hfields _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · rw [show xreg 1 (Arm.w .PC (xreg 30 w) w) = xreg 1 w from Arm.r_of_w_different (by decide),
      hOut 1 (by decide), hv1]
  · intro b hb
    rw [Arm.ArmState.mem_w_eq_mem, hwMem, hv.mem b (by rw [huNat]; unfold PrivateFrame at hb; omega)]
    apply hum b
    intro k hk heq
    apply hb
    rw [heq]
    change (spOf s).toNat - 16 - q.size ≤ (top + BitVec.ofNat 64 k).toNat ∧
      (top + BitVec.ofNat 64 k).toNat < (spOf s).toNat
    rw [addNat (by rw [htop]; omega), htop]
    constructor <;> omega

end E2E.MixedSpill
