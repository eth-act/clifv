import FV.E2E.I128AmodesAddress

namespace E2E.I128Amodes

open Backend Backend.Proof I128Stack

private def tailCode (r : Nat) (off : Disp) : List Line :=
  [.ins (pairInsn true r off) (some .heapOob), .ins (pairInsn false r off) (some .heapOob), .ins .ret]

private def candidate : List Line → Option Materialize
  | [.ins (.mov true (.x _) (.x 0)) none] => some .copy
  | [.ins (.aluImm12 .add true (.x _) (.x 0) ⟨k, false⟩) none] =>
    if h : k < 4096 then some (.add ⟨k, h⟩) else none
  | [.ins (.bfm .sBfm true (.x _) (.x 0) 0 31) none] => some .sext
  | [.ins (.aluRRRExtend .add true (.x _) (.x 0) (.x 1) .sxtw) none,
    .ins (.aluImm12 .add true (.x _) (.x _) ⟨k, false⟩) none] =>
    if h : k < 4096 then some (.indexed ⟨k, h⟩) else none
  | _ => none

structure Machine (fa : FnAsm) where
  label : Lbl
  r : Nat
  small : Small r
  disp : Disp
  materialize : Materialize
  bin : FnBin
  lines : fa.lines.toList = .label label :: (materialize.code r ++ tailCode r disp)
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = [⟨4 * (materialize.code r).length, .heapOob⟩,
    ⟨4 * ((materialize.code r).length + 1), .heapOob⟩]

def Machine.addr {fa : FnAsm} (q : Machine fa) : Addr := q.materialize.addr.disp q.disp.bits

def checkMachine (fa : FnAsm) : Option (Machine fa) := do
  let .label l :: code := fa.lines.toList | none
  let .ins .ret none :: _ :: .ins (.ldp (.x 0) (.x 1) (.unscaled (.x r) d)) (some .heapOob) :: pre :=
    code.reverse | none
  let off ← Disp.check d
  let p ← candidate pre.reverse
  if h : Small r ∧ fa.lines.toList = .label l :: (p.code r ++ tailCode r off) then
    match he : fa.layout with
    | .error _ => none
    | .ok bin =>
      if hm : bin.relocs = [] ∧
        bin.traps = [⟨4 * (p.code r).length, .heapOob⟩, ⟨4 * ((p.code r).length + 1), .heapOob⟩] then
        some ⟨l, r, h.1, off, p, bin, h.2, he, hm.1, hm.2⟩
      else none
  else none

private theorem run_eq (f : Arm.ArmState → Arm.ArmState) : ∀ n s, runX f n s = iterN f n s
  | 0, _ => rfl
  | n+1, s => run_eq f n (f s)

private theorem Machine.prefix_at {fa : FnAsm} (q : Machine fa) {k : Nat} {ln : Line}
    (h : (q.materialize.code q.r)[k]? = some ln) : fa.lines.toList[1 + k]? = some ln := by
  rw [q.lines, Nat.add_comm 1, List.getElem?_cons_succ, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

private def Machine.cut {fa : FnAsm} (q : Machine fa) : Nat := (q.materialize.code q.r).length

private theorem Machine.tail_at {fa : FnAsm} (q : Machine fa) {k : Nat} {ln : Line}
    (h : (tailCode q.r q.disp)[k]? = some ln) : fa.lines.toList[1 + q.cut + k]? = some ln := by
  rw [q.lines, show 1 + q.cut + k = (q.cut + k) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by unfold Machine.cut; omega)]
  simpa [Machine.cut] using h

private theorem Machine.begin_off {fa : FnAsm} (q : Machine fa) : lineOffset fa.lines.toList 1 = 0 := by
  simp [q.lines, lineOffset, Line.size]

private theorem Machine.load_off {fa : FnAsm} (q : Machine fa) :
    lineOffset fa.lines.toList (1 + q.cut) = 4 * q.cut := by
  have hd : fa.lines.toList.drop 1 = q.materialize.code q.r ++ tailCode q.r q.disp := by simp [q.lines]
  have hi : ∀ ln ∈ q.materialize.code q.r, ∃ i t, ln = .ins i t := by
    intro ln hn
    cases h : q.materialize <;> simp [h, Materialize.code] at hn
    all_goals first
    | subst ln; exact ⟨_, _, rfl⟩
    | rcases hn with rfl | rfl <;> exact ⟨_, _, rfl⟩
  unfold Machine.cut
  rw [lineOffset_drop_ins hd hi, q.begin_off, Nat.zero_add]

private theorem Machine.reaches {fa : FnAsm} (q : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (ent : AbiEntry q.bin base ra s) :
    let u := runX (ArmStepX X H fa) q.cut s
    Arm.r .PC u = base + BitVec.ofNat 64 (4 * q.cut) ∧ Arm.r .ERR u = .None ∧ u.program = q.bin.program base ∧
    pairAddr u q.r q.disp = q.addr.eval s ∧ u.mem = s.mem ∧
    ∀ fld, fld ≠ .PC → fld ≠ .GPR (rnum q.r) → Arm.r fld u = Arm.r fld s := by
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets q.layout
  have fit : 4 * q.bin.words.size ≤ 2 ^ 64 := by have := ent.fits; omega
  let env : Env := ⟨0, (lm[·]?)⟩
  obtain ⟨u, hs, keep, mem, addr⟩ := q.materialize.steps env q.small s
  have hRun : iterN (ArmStepX X H fa) q.cut s = u := by
    apply iterN_execLines q.layout hm fit (q.materialize.code q.r) 1 s u
      (fun _ _ h => q.prefix_at h) (q.materialize.hooked q.r) ent.program
    · rw [q.begin_off]; simpa using ent.pc
    · exact ent.err
    · rw [q.begin_off]; exact stepsOk_interOk hs ent.err
    · rw [q.begin_off]; exact hs.exec
  rw [run_eq, hRun]
  refine ⟨?_, hs.err.1.trans ent.err, hs.err.2.trans ent.program, ?_, mem, keep⟩
  · rw [hs.pc, ent.pc]; rfl
  · rw [pairAddr, addr, Machine.addr, Addr.disp_eval]

private theorem Machine.decode_pair_load {fa : FnAsm} (q : Machine fa) {base : BitVec 64} {u : Arm.ArmState}
    (fit : 4 * q.bin.words.size ≤ 2 ^ 64) (prog : u.program = q.bin.program base)
    (pc : Arm.r .PC u = base + BitVec.ofNat 64 (4 * q.cut)) :
    Concurrency.ArmFoot.decodeAt u = some (pairOp true q.r q.disp) := by
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets q.layout
  have hj := q.tail_at (k := 0) (ln := .ins (pairInsn true q.r q.disp) (some .heapOob)) rfl
  rw [Nat.add_zero] at hj
  obtain ⟨h4, w, hw, hk⟩ := FnAsm.layout_word q.layout hm hj rfl
  have hfetch : Arm.fetch_inst (Arm.r .PC u) u = some w := by
    rw [Arm.fetch_inst_from_program, prog, pc, ← q.load_off]
    have := FnBin.program_find (base := base) (by have := (FnAsm.layout_size q.layout).1; omega) hk
    rwa [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)] at this
  obtain ⟨a, ha, hd⟩ := Insn.decode_encode hw
  rw [pair_enc true _ q.small q.disp] at ha
  cases ha
  simp only [Concurrency.ArmFoot.decodeAt, hfetch, hd]

/-- At an invalid CLIF address the matched LDP stops at the correct trap-table entry,
and actually faults if that 16-byte read is denied by the process memory map. -/
theorem Machine.fault {fa : FnAsm} (q : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {mp : ArmFault.MemMap}
    (ent : AbiEntry q.bin base ra s)
    (bad : ∃ k < 16, (mp (q.addr.eval s + BitVec.ofNat 64 k)).allows .R = false) :
    TrapAtF mp q.bin base .heapOob (runX (ArmStepX X H fa) q.cut s) := by
  obtain ⟨pc, err, prog, addr, _, _⟩ := q.reaches (X := X) (H := H) ent
  let u := runX (ArmStepX X H fa) q.cut s
  have fit : 4 * q.bin.words.size ≤ 2 ^ 64 := by have := ent.fits; omega
  have dec : Concurrency.ArmFoot.decodeAt u = some (pairOp true q.r q.disp) := q.decode_pair_load fit prog pc
  have hf := load_fault q.small q.disp u (by rwa [addr])
  refine ⟨⟨err, ⟨4 * q.cut, .heapOob⟩, ?_, rfl, pc⟩, ?_⟩
  · rw [q.traps]; exact List.mem_cons_self
  · change ArmFault.Faults mp u
    simp only [ArmFault.Faults, Concurrency.ArmInstFoot.stepEvs, dec, show Arm.read_err u = .None from err, ite_true]
    exact hf

private theorem run_add {X : ExtSem} {H : ArmHooks} (fa : FnAsm) (n k : Nat) (s : Arm.ArmState) :
    runX (ArmStepX X H fa) (n + k) s = runX (ArmStepX X H fa) k (runX (ArmStepX X H fa) n s) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.succ_add]; exact ih _

/-- The decoded load reads both result registers from the pre-load address. The
scratch register survives the load; the store therefore uses the same address and
exact data, and RET leaves the ABI callee-saved state unchanged. -/
theorem Machine.run {fa : FnAsm} (q : Machine fa) {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} (ent : AbiEntry q.bin base ra s) :
    let v := Arm.read_mem_bytes 16 (q.addr.eval s) s
    let final := runX (ArmStepX X H fa) (q.cut + 3) s
    ArmRet ra s final ∧ xreg 1 final ++ xreg 0 final = v ∧
      final.mem = (Arm.write_mem_bytes 16 (q.addr.eval s) v s).mem := by
  let u := runX (ArmStepX X H fa) q.cut s
  let A := q.addr.eval s
  let w := Arm.w .PC (Arm.r .PC u + 4#64) (readPair u A 0 1)
  let z := Arm.w .PC (Arm.r .PC w + 4#64) (writePair w A 0 1)
  obtain ⟨pc, err, prog, addr, mem, keep⟩ := q.reaches (X := X) (H := H) ent
  change Arm.r .ERR u = .None at err
  change u.mem = s.mem at mem
  change pairAddr u q.r q.disp = A at addr
  obtain ⟨lm, hm⟩ := FnAsm.layout_labelOffsets q.layout
  have fit : 4 * q.bin.words.size ≤ 2 ^ 64 := by have := ent.fits; omega
  have loadLine : fa.lines.toList[1 + q.cut]? = some (.ins (pairInsn true q.r q.disp) (some .heapOob)) := by
    simpa using q.tail_at (k := 0) rfl
  have storeLine := q.tail_at (k := 1) (ln := .ins (pairInsn false q.r q.disp) (some .heapOob)) rfl
  have retLine := q.tail_at (k := 2) (ln := .ins .ret) rfl
  have hn0 : (.GPR (rnum q.r) : Arm.StateField) ≠ .GPR (rnum 0) :=
    eq_register (by have := q.small.2; omega) (by decide) (by have := q.small.1; omega)
  have hn1 : (.GPR (rnum q.r) : Arm.StateField) ≠ .GPR (rnum 1) :=
    eq_register (by have := q.small.2; omega) (by decide) (by have := q.small.1; omega)
  have load := exec_load q.small q.disp u
  rw [show pairAddr u q.r q.disp = A from addr] at load
  have storeAddr : pairAddr w q.r q.disp = A := by
    have hbase : xreg q.r w = xreg q.r u := by
      change Arm.r (.GPR (rnum q.r)) w = Arm.r (.GPR (rnum q.r)) u
      simp only [w, readPair, Arm.r_of_w_different (by simp : (.GPR (rnum q.r) : Arm.StateField) ≠ .PC),
        Arm.r_of_w_different hn0, Arm.r_of_w_different hn1]
    rw [pairAddr, hbase]
    exact addr
  have store := exec_store q.small q.disp w
  rw [storeAddr] at store
  have wProg : w.program = q.bin.program base := (congrArg Arm.ArmState.program load).symm.trans
    ((Arm.ProgKeep.exec_inst_program _ _).trans prog)
  have zProg : z.program = q.bin.program base := (congrArg Arm.ArmState.program store).symm.trans
    ((Arm.ProgKeep.exec_inst_program _ _).trans wProg)
  have uPC : Arm.r .PC u = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (1 + q.cut)) := by rw [q.load_off]; exact pc
  have wPC : Arm.r .PC w = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (1 + q.cut + 1)) := by
    rw [lineOffset_succ _ _ _ loadLine, BitVec.ofNat_add, ← BitVec.add_assoc, ← uPC]
    exact Arm.r_of_w_same
  have zPC : Arm.r .PC z = base + BitVec.ofNat 64 (lineOffset fa.lines.toList (1 + q.cut + 2)) := by
    rw [show 1 + q.cut + 2 = (1 + q.cut + 1) + 1 by omega, lineOffset_succ _ _ _ storeLine,
      BitVec.ofNat_add, ← BitVec.add_assoc, ← wPC]
    exact Arm.r_of_w_same
  have wErr : Arm.r .ERR w = .None := by
    simp [w, readPair, Arm.r_of_w_different, err]
  have zErr : Arm.r .ERR z = .None := by
    simp [z, writePair, Arm.r_of_w_different, Arm.r_of_write_mem_bytes, wErr]
  obtain ⟨ai, hi, hstep⟩ := armStepX_ins (X := X) (H := H) q.layout hm fit loadLine rfl prog uPC err
  rw [pair_enc true _ q.small q.disp] at hi; cases hi
  have step₁ : ArmStepX X H fa u = w := hstep.trans load
  obtain ⟨aj, hj, hstep⟩ := armStepX_ins (X := X) (H := H) q.layout hm fit storeLine rfl wProg wPC wErr
  rw [pair_enc false _ q.small q.disp] at hj; cases hj
  have step₂ : ArmStepX X H fa w = z := hstep.trans store
  obtain ⟨ak, hk, hstep⟩ := armStepX_ins (X := X) (H := H) q.layout hm fit retLine rfl zProg zPC zErr
  obtain ⟨a', he, hx⟩ := exec_ret ⟨lineOffset fa.lines.toList (1 + q.cut + 2), (lm[·]?)⟩ z
  rw [hk] at he; cases he
  let final := Arm.w .PC (xreg 30 z) z
  have hfinal : runX (ArmStepX X H fa) (q.cut + 3) s = final := by
    rw [run_add, show runX (ArmStepX X H fa) 3 u = ArmStepX X H fa (ArmStepX X H fa (ArmStepX X H fa u)) from rfl,
      step₁, step₂, hstep, hx]
  have kept (fld : Arm.StateField) (hp : fld ≠ .PC) (h0 : fld ≠ .GPR (rnum 0)) (h1 : fld ≠ .GPR (rnum 1))
      (hr : fld ≠ .GPR (rnum q.r)) : Arm.r fld final = Arm.r fld s := by
    simp only [final, z, w, writePair, readPair, Arm.r_of_w_different hp,
      Arm.r_of_write_mem_bytes, Arm.r_of_w_different h0, Arm.r_of_w_different h1]
    exact keep _ hp hr
  have zval (i : Nat) : xreg i z = xreg i w := by
    simp [z, writePair, xreg, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]
  have wval : xreg 1 w ++ xreg 0 w = Arm.read_mem_bytes 16 A s := by
    have eq : Arm.read_mem_bytes 16 A u = Arm.read_mem_bytes 16 A s :=
      read_mem_bytes_congr 16 A fun _ _ => congrFun mem _
    change Arm.r (.GPR (rnum 1)) w ++ Arm.r (.GPR (rnum 0)) w = Arm.read_mem_bytes 16 A s
    simp only [w, readPair, Arm.r_of_w_different (by decide : (.GPR (rnum 0) : Arm.StateField) ≠ .PC),
      Arm.r_of_w_different (by decide : (.GPR (rnum 1) : Arm.StateField) ≠ .PC),
      Arm.r_of_w_same, Arm.r_of_w_different (by decide : (.GPR (rnum 0) : Arm.StateField) ≠ .GPR (rnum 1)),
      BitVec.extractLsb'_append_extractLsb', eq]
  have rKeep (n : Nat) (lo : 19 ≤ n) (hi : n < 32) : xreg n final = xreg n s :=
    kept _ (by simp) (eq_register hi (by decide) (by omega)) (eq_register hi (by decide) (by omega))
      (eq_register hi (by have := q.small.2; omega) (by have := q.small.2; omega))
  have raEq : xreg 30 z = ra := by
    have hh : xreg 30 final = xreg 30 z := Arm.r_of_w_different (by simp)
    rw [← hh, rKeep 30 (by decide) (by decide)]; exact ent.lr
  rw [hfinal]
  refine ⟨⟨?_, ?_, rKeep 31 (by decide) (by decide), ?_, ?_⟩, ?_, ?_⟩
  · rw [show Arm.r .PC final = xreg 30 z from Arm.r_of_w_same, raEq]
  · exact (Arm.r_of_w_different (by simp : Arm.StateField.ERR ≠ .PC)).trans zErr
  · intro n hn
    simp [calleeSavedX] at hn
    obtain ⟨i, hi, rfl⟩ := hn
    exact rKeep _ (by omega) (by omega)
  · intro n _ _
    exact congrArg (BitVec.setWidth 64) (kept _ (by simp) (by simp) (by simp) (by simp))
  · change Arm.r (.GPR (rnum 1)) final ++ Arm.r (.GPR (rnum 0)) final = Arm.read_mem_bytes 16 A s
    simp only [final, Arm.r_of_w_different (by decide : (.GPR (rnum 1) : Arm.StateField) ≠ .PC),
      Arm.r_of_w_different (by decide : (.GPR (rnum 0) : Arm.StateField) ≠ .PC)]
    change xreg 1 z ++ xreg 0 z = Arm.read_mem_bytes 16 A s
    rw [zval 1, zval 0, wval]
  · have wm : w.mem = s.mem := by simp [w, readPair, Arm.ArmState.mem_w_eq_mem, mem]
    change final.mem = (Arm.write_mem_bytes 16 A (Arm.read_mem_bytes 16 A s) s).mem
    simp [final, z, writePair, Arm.ArmState.mem_w_eq_mem, Arm.Memory.write_mem_bytes_eq_mem_write_bytes, wm, wval]

end E2E.I128Amodes
