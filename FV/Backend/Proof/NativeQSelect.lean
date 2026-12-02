import FV.Backend.Proof.RegallocCSem
import FV.Backend.Proof.EncodeStep
import FV.Backend.Proof.RegallocFwd

namespace Backend.Proof

set_option autoImplicit false

private def qmov (d n : BitVec 5) : Arm.ArmInst :=
  .DPSFP (.Advanced_simd_three_same { Q := 1, U := 0, size := 2, Rm := n, opcode := 3, Rn := n, Rd := d })

private def qbranch (cond : Cond) : Arm.ArmInst :=
  .BR (.Cond_branch_imm { imm19 := 3, o0 := 0, cond := cond.bits })

private def qskip : Arm.ArmInst :=
  .BR (.Uncond_branch_imm { op := 0, imm26 := 2 })

private theorem qmov_encoded (env : Env) (d n : Nat) (hd : d ≤ 31) (hn : n ≤ 31) :
    (Insn.fpuMove128 (.v d) (.v n)).toArmInst env =
      .ok (qmov (rnum d) (rnum n)) := by
  simp [Insn.toArmInst, Insn.armFields, Reg.encV, hd, hn, qmov, rnum,
    pure, Except.pure, bind, Except.bind]
  rfl

private theorem qbranch_encoded (env : Env) (cond : Cond) :
    (Insn.bcondRel cond 12).toArmInst env = .ok (qbranch cond) := rfl

private theorem qskip_encoded (env : Env) : (Insn.b .skip).toArmInst env = .ok qskip := by
  have h : env.rel .skip = .ok 8 := by
    simp only [Env.rel, Env.target]
    congr 1
    omega
  simp [Insn.toArmInst, Insn.armFields, Env.pcRel, h, qskip, pure, Except.pure, bind, Except.bind]
  rfl

private theorem qmov_step (s : Arm.ArmState) (d n : BitVec 5) :
    Arm.exec_inst (qmov d n) s =
      Arm.w .PC (Arm.read_pc s + 4) (Arm.w (.SFP d) (Arm.r (.SFP n) s) s) := by
  simp [qmov, Arm.exec_inst, Arm.DPSFP.exec_advanced_simd_three_same, Arm.DPSFP.exec_logic_vector,
    Arm.DPSFP.decode_logical_op, Arm.DPSFP.logic_vector_op, Arm.write_pc, Arm.read_sfp,
    Arm.write_sfp, Arm.read_pc, Arm.r_of_w_different]

private theorem qbranch_step (s : Arm.ArmState) (cond : Cond) :
    Arm.exec_inst (qbranch cond) s = Arm.w .PC
      (Arm.read_pc s + if Arm.ConditionHolds cond.bits s then 12 else 4) s := by
  have hc : Arm.BR.Cond_branch_imm_inst.condition_holds
      { imm19 := 3, o0 := 0, cond := cond.bits } s = Arm.ConditionHolds cond.bits s := rfl
  simp only [qbranch, Arm.exec_inst, Arm.BR.exec_cond_branch_imm, hc]
  split
  · have hfixed : Arm.BR.Cond_branch_imm_inst.branch_taken_pc
        { imm19 := 3, o0 := 0, cond := cond.bits } (Arm.read_pc s) = Arm.read_pc s + 12 := by
      unfold Arm.BR.Cond_branch_imm_inst.branch_taken_pc
      have hoff : (3#19 ++ 0#2).signExtend 64 = 12#64 := by decide
      exact congrArg (Arm.read_pc s + ·) hoff
    rw [hfixed]
    rfl
  · rfl

private theorem qskip_step (s : Arm.ArmState) :
    Arm.exec_inst qskip s = Arm.w .PC (Arm.read_pc s + 8) s := by
  rfl

/-- State transitions of the three instruction forms in an emitted Q-select. -/
theorem qSelect_line_sem (env : Env) (s : Arm.ArmState) (cond : Cond)
    (d n : Nat) (hd : d ≤ 31) (hn : n ≤ 31) :
    (Insn.bcondRel cond 12).sem env s =
      .ok (Arm.w .PC (Arm.read_pc s + if Arm.ConditionHolds cond.bits s then 12 else 4) s) ∧
    (Insn.fpuMove128 (.v d) (.v n)).sem env s =
      .ok (Arm.w .PC (Arm.read_pc s + 4) (Arm.w (.SFP (rnum d)) (Arm.r (.SFP (rnum n)) s) s)) ∧
    (Insn.b .skip).sem env s = .ok (Arm.w .PC (Arm.read_pc s + 8) s) := by
  simp [Insn.sem, qbranch_encoded, qmov_encoded env d n hd hn, qskip_encoded,
    Functor.map, Except.map, qbranch_step, qmov_step, qskip_step]

/-- Run the emitted select diamond along its actual path. Both paths reach the
same successor and copy a complete SIMD register without changing other fields. -/
theorem nativeQSelect_step (s : Arm.ArmState) (d n m : BitVec 5) (cond : Cond) :
    (let branch := Arm.exec_inst (qbranch cond) s
     if Arm.read_pc branch = Arm.read_pc s + 12 then Arm.exec_inst (qmov d n) branch
     else Arm.exec_inst qskip (Arm.exec_inst (qmov d m) branch)) =
      Arm.w .PC (Arm.read_pc s + 16)
        (Arm.w (.SFP d) (if Arm.ConditionHolds cond.bits s then Arm.r (.SFP n) s
          else Arm.r (.SFP m) s) s) := by
  simp only [qbranch_step, Arm.read_pc, Arm.r_of_w_same]
  split
  · simp [qmov_step, Arm.read_pc, Arm.r_of_w_same, Arm.r_of_w_different, BitVec.add_assoc,
      Arm.w_of_w_commute (fld1 := .SFP d) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]
  · have hne : Arm.r .PC s + 4#64 ≠ Arm.r .PC s + 12#64 := by bv_omega
    simp [hne, qmov_step, qskip_step, Arm.read_pc, Arm.r_of_w_same, Arm.r_of_w_different,
      Arm.w_of_w_commute (fld1 := .SFP d) (fld2 := .PC) (by simp), Arm.w_of_w_shadow, BitVec.add_assoc]

/-- Select's four emitted instructions decode and execute at their local offsets. -/
theorem nativeQSelect_encoded (env : Env) (ctx : FnCtx) (ps : PState)
    (d n m : Nat) (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (cond : Cond) :
    ∃ a b c e,
      (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps =
        .ok ([.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
          .ins (.fpuMove128 (.v d) (.v n))], ps) ∧
      (Insn.bcondRel cond 12).toArmInst env = .ok a ∧
      (Insn.fpuMove128 (.v d) (.v m)).toArmInst {env with pc := env.pc + 4} = .ok b ∧
      (Insn.b .skip).toArmInst {env with pc := env.pc + 8} = .ok c ∧
      (Insn.fpuMove128 (.v d) (.v n)).toArmInst {env with pc := env.pc + 12} = .ok e ∧
      ∀ s : Arm.ArmState,
        (let t := Arm.exec_inst a s
         if Arm.read_pc t = Arm.read_pc s + 12 then Arm.exec_inst e t
         else Arm.exec_inst c (Arm.exec_inst b t)) =
          Arm.w .PC (Arm.read_pc s + 16)
            (Arm.w (.SFP (rnum d)) (if Arm.ConditionHolds cond.bits s
              then Arm.r (.SFP (rnum n)) s else Arm.r (.SFP (rnum m)) s) s) := by
  refine ⟨_, _, _, _, rfl, qbranch_encoded env cond, qmov_encoded _ d m hd hm,
    qskip_encoded _, qmov_encoded _ d n hd hn, ?_⟩
  intro s
  exact nativeQSelect_step s (rnum d) (rnum n) (rnum m) cond

/-- Execute the local branch expansion via its encoded instructions, without
requiring the straight-line runner to follow an internal branch. -/
def execQSelect (env : Env) (d n m : Nat) (cond : Cond) (s : Arm.ArmState) :
    Option Arm.ArmState := do
  let .ok ([.ins ia _, .ins ib _, .ins ic _, .ins ie _], _) :=
    (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines {k := 0, slotBase := 0} {} | none
  let a ← (ia.toArmInst env).toOption
  let b ← (ib.toArmInst { env with pc := env.pc + 4 }).toOption
  let c ← (ic.toArmInst { env with pc := env.pc + 8 }).toOption
  let e ← (ie.toArmInst { env with pc := env.pc + 12 }).toOption
  let t := Arm.exec_inst a s
  pure (if Arm.read_pc t = Arm.read_pc s + 12 then Arm.exec_inst e t
    else Arm.exec_inst c (Arm.exec_inst b t))

theorem execQSelect_ok (env : Env) (d n m : Nat) (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (cond : Cond) (s : Arm.ArmState) :
    execQSelect env d n m cond s = some
      (Arm.w .PC (Arm.read_pc s + 16)
        (Arm.w (.SFP (rnum d)) (if Arm.ConditionHolds cond.bits s
          then Arm.r (.SFP (rnum n)) s else Arm.r (.SFP (rnum m)) s) s)) := by
  obtain ⟨a, b, c, e, hl, ha, hb, hc, he, h⟩ := nativeQSelect_encoded
    env {k := 0, slotBase := 0} {} d n m hd hn hm cond
  unfold execQSelect
  rw [hl]
  dsimp only
  rw [ha, hb, hc, he]
  exact congrArg some (h s)

/-- Execute a physical native Q select using the branch-aware runner. -/
def execQSelectInst (env : Env) : MInst → Arm.ArmState → Option Arm.ArmState
  | .vecCSel (.v d) (.v n) (.v m) c => execQSelect env d n m c
  | _ => fun _ => none

/-- The virtual select reads the whole chosen operand and leaves the world unchanged. -/
def qSelectSem : Sem
  | .vecCSel _ _ _ c, [a, b], w => some ([if Arm.ConditionHolds c.bits w then a else b], w, .next)
  | _, _, _ => none

theorem os_qSelect (F : BitVec 64 → Prop) (env : Env) (d n m : Nat) (c : Cond) :
    OperandsSound F (execQSelectInst env) qSelectSem
      (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) c) := by
  intro check wh ops regs i' s w outs w' hops hst hasg hw _ _ hsem
  have hops' : ops = #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .float, .use, .early, .reg⟩,
      ⟨m, .float, .use, .early, .reg⟩] := Except.ok.inj hops.symm
  subst ops
  have ha := allocOk_of_checkStatic hst
  obtain ⟨rd, rn, rm, rfl⟩ := regs3 ha.size
  have hf := ha.fits
  simp [RegFits] at hf
  obtain ⟨⟨D, rfl, hD⟩, ⟨N, rfl, hN⟩, ⟨M, rfl, hM⟩⟩ := hf
  have hassign : i' = .vecCSel (.v D) (.v N) (.v M) c := (Except.ok.inj hasg).symm
  subst i'
  simp [qSelectSem, useVals, Operand.isUse] at hsem
  obtain ⟨rfl, rfl, -⟩ := hsem
  have hc := ConditionHolds_sameWorld hw c.bits
  let v := if Arm.ConditionHolds c.bits w then regVal s (.v N) else regVal s (.v M)
  let t := Arm.w .PC (Arm.read_pc s + 16) (Arm.w (.SFP (rnum D)) v s)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change execQSelect env D N M c s = some t
    rw [execQSelect_ok _ _ _ _ (by omega) (by omega) (by omega), hc]
    rfl
  · exact SameWorld.w_left (by simp [Masked]) (SameWorld.w_left (by simp [Masked]) hw)
  · refine ⟨?_, ?_, ?_⟩
    · simp [t, spOf, Arm.r_of_w_different]
    · intro a _
      simp [t, Arm.ArmState.mem_w_eq_mem]
    · simp [t, Arm.r_of_w_different]
  · intro p hp
    have hp' : p = ((⟨d, .float, .def, .late, .reg⟩, .v D), v) := by
      simpa [defRegs, Operand.isDef, v] using hp
    subst p
    simp [t, regVal, Arm.r_of_w_different, Arm.r_of_w_same]
  · intro r hr hnd _
    have hne : .v D ≠ r := hnd ⟨⟨d, .float, .def, .late, .reg⟩, .v D⟩ (by simp) rfl
    rcases allocatable_cases hr with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
    · simp [t, regVal, Arm.r_of_w_different]
    · have hneq : rnum k ≠ rnum D := rnum_ne (by omega) (by omega) (by
        intro e
        subst k
        exact hne rfl)
      simp [t, regVal, Arm.r_of_w_different, hneq]
  · intro r hr
    simp [MInst.clobbers] at hr

/-- Execute the select diamond by fetching and decoding its four laid-out
words. The taken arm uses two machine steps; the other uses three. -/
theorem execQSelect_fetch_step (env : Env) (s : Arm.ArmState) (d n m : Nat) (cond : Cond)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (herr : Arm.r .ERR s = .None)
    (words : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (ha : Arm.fetch_inst (Arm.read_pc s) s = some words.1)
    (hb : Arm.fetch_inst (Arm.read_pc s + 4) s = some words.2.1)
    (hc : Arm.fetch_inst (Arm.read_pc s + 8) s = some words.2.2.1)
    (he : Arm.fetch_inst (Arm.read_pc s + 12) s = some words.2.2.2)
    (hda : ((Insn.bcondRel cond 12).toArmInst env).toOption = Arm.decode_raw_inst words.1)
    (hdb : ((Insn.fpuMove128 (.v d) (.v m)).toArmInst {env with pc := env.pc + 4}).toOption =
      Arm.decode_raw_inst words.2.1)
    (hdc : ((Insn.b .skip).toArmInst {env with pc := env.pc + 8}).toOption =
      Arm.decode_raw_inst words.2.2.1)
    (hde : ((Insn.fpuMove128 (.v d) (.v n)).toArmInst {env with pc := env.pc + 12}).toOption =
      Arm.decode_raw_inst words.2.2.2)
    (step : Arm.ArmState → Arm.ArmState)
    (hstep : ∀ u, u.program = s.program → Arm.r .ERR u = .None →
      Arm.read_pc u ∈ [Arm.read_pc s, Arm.read_pc s + 4, Arm.read_pc s + 8, Arm.read_pc s + 12] →
      step u = Arm.stepi u) :
    execQSelect env d n m cond s =
      some (iterN step (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  have da := (congrArg Except.toOption (qbranch_encoded env cond)).symm.trans hda
  have db := (congrArg Except.toOption (qmov_encoded {env with pc := env.pc + 4} d m hd hm)).symm.trans hdb
  have dc := (congrArg Except.toOption (qskip_encoded {env with pc := env.pc + 8})).symm.trans hdc
  have de := (congrArg Except.toOption (qmov_encoded {env with pc := env.pc + 12} d n hd hn)).symm.trans hde
  have first := (hstep s rfl herr (by simp)).trans
    (Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ herr rfl ha da.symm)
  have stepPC {pc : BitVec 64} {word : BitVec 32} {inst : Arm.ArmInst}
      (hp : pc ∈ [Arm.read_pc s, Arm.read_pc s + 4, Arm.read_pc s + 8, Arm.read_pc s + 12])
      (hf : Arm.fetch_inst pc s = some word) (hi : Arm.decode_raw_inst word = some inst) :
      step (Arm.w .PC pc s) = Arm.exec_inst inst (Arm.w .PC pc s) := by
    have he : Arm.r .ERR (Arm.w .PC pc s) = .None := by
      simpa only [Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC)] using herr
    have hpc : Arm.read_pc (Arm.w .PC pc s) = pc := Arm.r_of_w_same
    exact (hstep _ (Arm.w_program ..) he (by rwa [hpc])).trans
      (Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst _ pc word inst he hpc
        (by rwa [Arm.fetch_inst_of_w]) hi)
  rw [execQSelect_ok env d n m hd hn hm]
  by_cases ht : Arm.ConditionHolds cond.bits s
  · simp only [ht, ite_true, iterN, first, qbranch_step]
    rw [stepPC (by simp) he de.symm, qmov_step]
    simp [Arm.read_pc, Arm.r_of_w_same, Arm.r_of_w_different, BitVec.add_assoc,
      Arm.w_of_w_commute (fld1 := .SFP (rnum d)) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]
  · simp only [ht, Bool.false_eq_true, ite_false, iterN, first, qbranch_step]
    rw [stepPC (by simp) hb db.symm, qmov_step]
    simp only [Arm.read_pc, Arm.r_of_w_same, BitVec.add_assoc,
      Arm.r_of_w_different (by simp : Arm.StateField.SFP (rnum m) ≠ .PC),
      show (4 + 4 : BitVec 64) = 8 by decide,
      Arm.w_of_w_commute (fld1 := .SFP (rnum d)) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]
    let u := Arm.w .PC (Arm.read_pc s + 8)
      (Arm.w (.SFP (rnum d)) (Arm.r (.SFP (rnum m)) s) s)
    have herr' : Arm.r .ERR u = .None := by
      simpa only [u, Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC),
        Arm.r_of_w_different (by simp : Arm.StateField.ERR ≠ .SFP (rnum d))] using herr
    have hp : Arm.read_pc u = Arm.read_pc s + 8 := Arm.r_of_w_same
    have hlast : step u = Arm.exec_inst qskip u :=
      (hstep u (by simp only [u, Arm.w_program]) herr' (by simp [hp])).trans
        (Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst u _ _ _ herr' hp
          (by dsimp only [u]; rwa [Arm.fetch_inst_of_w, Arm.fetch_inst_of_w]) dc.symm)
    unfold u Arm.read_pc at hlast
    rw [hlast, qskip_step]
    simp [Arm.read_pc, Arm.r_of_w_same, Arm.w_of_w_shadow, BitVec.add_assoc]

theorem execQSelect_fetch (env : Env) (s : Arm.ArmState) (d n m : Nat) (cond : Cond)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (herr : Arm.r .ERR s = .None)
    (words : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32)
    (ha : Arm.fetch_inst (Arm.read_pc s) s = some words.1)
    (hb : Arm.fetch_inst (Arm.read_pc s + 4) s = some words.2.1)
    (hc : Arm.fetch_inst (Arm.read_pc s + 8) s = some words.2.2.1)
    (he : Arm.fetch_inst (Arm.read_pc s + 12) s = some words.2.2.2)
    (hda : ((Insn.bcondRel cond 12).toArmInst env).toOption = Arm.decode_raw_inst words.1)
    (hdb : ((Insn.fpuMove128 (.v d) (.v m)).toArmInst {env with pc := env.pc + 4}).toOption =
      Arm.decode_raw_inst words.2.1)
    (hdc : ((Insn.b .skip).toArmInst {env with pc := env.pc + 8}).toOption =
      Arm.decode_raw_inst words.2.2.1)
    (hde : ((Insn.fpuMove128 (.v d) (.v n)).toArmInst {env with pc := env.pc + 12}).toOption =
      Arm.decode_raw_inst words.2.2.2) :
    execQSelect env d n m cond s =
      some (Arm.run (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  have hr := execQSelect_fetch_step env s d n m cond hd hn hm herr words ha hb hc he hda hdb hdc hde
    Arm.stepi (fun _ _ _ _ => rfl)
  rw [hr]
  split <;> rfl

/-- Encoder-produced words suffice for the fetched select proof. -/
theorem execQSelect_encoded_run (env : Env) (s : Arm.ArmState) (d n m : Nat) (cond : Cond)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (herr : Arm.r .ERR s = .None)
    {a b c e : BitVec 32}
    (ha : (Insn.bcondRel cond 12).encode env = .ok a)
    (hb : (Insn.fpuMove128 (.v d) (.v m)).encode {env with pc := env.pc + 4} = .ok b)
    (hc : (Insn.b .skip).encode {env with pc := env.pc + 8} = .ok c)
    (he : (Insn.fpuMove128 (.v d) (.v n)).encode {env with pc := env.pc + 12} = .ok e)
    (fa : Arm.fetch_inst (Arm.read_pc s) s = some a)
    (fb : Arm.fetch_inst (Arm.read_pc s + 4) s = some b)
    (fc : Arm.fetch_inst (Arm.read_pc s + 8) s = some c)
    (fe : Arm.fetch_inst (Arm.read_pc s + 12) s = some e) :
    execQSelect env d n m cond s =
      some (Arm.run (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  have decode {i : Insn} {env : Env} {word : BitVec 32} (h : i.encode env = .ok word) :
      (i.toArmInst env).toOption = Arm.decode_raw_inst word := by
    obtain ⟨a, hi, hd⟩ := Insn.decode_encode h
    rw [hi, hd]
    rfl
  exact execQSelect_fetch env s d n m cond hd hn hm herr (a, b, c, e)
    fa fb fc fe (decode ha) (decode hb) (decode hc) (decode he)

/-- Run the native select from the actual laid-out function image. The
line slice fixes the ordering and offsets of all four instructions. -/
theorem execQSelect_layout_step {fa : FnAsm} {bin : FnBin} {labels : Std.HashMap Lbl Nat}
    {base : BitVec 64} {s : Arm.ArmState} {j k d n m : Nat} {cond : Cond}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (4 * k)) (herr : Arm.r .ERR s = .None)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (ha : fa.lines.toList[j]? = some (.ins (.bcondRel cond 12)))
    (hb : fa.lines.toList[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))))
    (hc : fa.lines.toList[j + 2]? = some (.ins (.b .skip)))
    (he : fa.lines.toList[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))))
    (oa : lineOffset fa.lines.toList j = 4 * k)
    (ob : lineOffset fa.lines.toList (j + 1) = 4 * (k + 1))
    (oc : lineOffset fa.lines.toList (j + 2) = 4 * (k + 2))
    (oe : lineOffset fa.lines.toList (j + 3) = 4 * (k + 3))
    (step : Arm.ArmState → Arm.ArmState)
    (hstep : ∀ u, u.program = s.program → Arm.r .ERR u = .None →
      Arm.read_pc u ∈ [Arm.read_pc s, Arm.read_pc s + 4, Arm.read_pc s + 8, Arm.read_pc s + 12] →
      step u = Arm.stepi u) :
    execQSelect ⟨4 * k, (labels[·]?)⟩ d n m cond s =
      some (iterN step (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  have word {idx off : Nat} {i : Insn}
      (hi : fa.lines.toList[idx]? = some (.ins i))
      (ho : lineOffset fa.lines.toList idx = 4 * off) :
      ∃ w, i.encode ⟨4 * off, (labels[·]?)⟩ = .ok w ∧
        Arm.fetch_inst (base + BitVec.ofNat 64 (4 * off)) s = some w := by
    obtain ⟨_, w, hw, hbin⟩ := FnAsm.layout_word h hl hi rfl
    rw [ho] at hw hbin
    have hk : 4 * off / 4 = off := by omega
    rw [hk] at hbin
    refine ⟨w, hw, ?_⟩
    rw [Arm.fetch_inst_from_program, hprog]
    exact FnBin.program_find hsz hbin
  obtain ⟨a, ea, fa'⟩ := word ha oa
  obtain ⟨b, eb, fb'⟩ := word hb ob
  obtain ⟨c, ec, fc'⟩ := word hc oc
  obtain ⟨e, ee, fe'⟩ := word he oe
  have decode {i : Insn} {env : Env} {w : BitVec 32} (h : i.encode env = .ok w) :
      (i.toArmInst env).toOption = Arm.decode_raw_inst w := by
    obtain ⟨a, hi, hd⟩ := Insn.decode_encode h
    rw [hi, hd]
    rfl
  refine execQSelect_fetch_step _ s d n m cond hd hn hm herr (a, b, c, e)
    ?_ ?_ ?_ ?_ (decode ea) (decode ?_) (decode ?_) (decode ?_) step hstep
  rotate_right 3
  · simpa only [Nat.mul_add, Nat.mul_one] using eb
  · simpa only [Nat.mul_add] using ec
  · simpa only [Nat.mul_add] using ee
  · simpa only [hpc] using fa'
  · simpa only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 1) = 4 by decide] using fb'
  · simpa only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 2) = 8 by decide] using fc'
  · simpa only [hpc, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc,
      show BitVec.ofNat 64 (4 * 3) = 12 by decide] using fe'

theorem execQSelect_layout_run {fa : FnAsm} {bin : FnBin} {labels : Std.HashMap Lbl Nat}
    {base : BitVec 64} {s : Arm.ArmState} {j k d n m : Nat} {cond : Cond}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (4 * k)) (herr : Arm.r .ERR s = .None)
    (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (ha : fa.lines.toList[j]? = some (.ins (.bcondRel cond 12)))
    (hb : fa.lines.toList[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))))
    (hc : fa.lines.toList[j + 2]? = some (.ins (.b .skip)))
    (he : fa.lines.toList[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))))
    (oa : lineOffset fa.lines.toList j = 4 * k)
    (ob : lineOffset fa.lines.toList (j + 1) = 4 * (k + 1))
    (oc : lineOffset fa.lines.toList (j + 2) = 4 * (k + 2))
    (oe : lineOffset fa.lines.toList (j + 3) = 4 * (k + 3)) :
    execQSelect ⟨4 * k, (labels[·]?)⟩ d n m cond s =
      some (Arm.run (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  rw [execQSelect_layout_step h hl hsz hprog hpc herr hd hn hm ha hb hc he oa ob oc oe
    Arm.stepi (fun _ _ _ _ => rfl)]
  split <;> rfl

private theorem select_lineOffset_next {L : List Line} {j : Nat} {i : Insn}
    (h : L[j]? = some (.ins i)) : lineOffset L (j + 1) = lineOffset L j + 4 := by
  induction L generalizing j with
  | nil => simp at h
  | cons ln L ih =>
    cases j with
    | zero =>
      have he : ln = .ins i := by simpa using h
      subst ln
      simp [Line.size]
    | succ j =>
      have ht : L[j]? = some (.ins i) := by simpa using h
      simp only [lineOffset_cons_succ, ih ht]
      omega

/-- A slice recorded by the allocated emitter is enough to locate the
select's instructions: their offsets are derived from the emitted lines. -/
theorem execQSelect_emitted_run {fa : FnAsm} {bin : FnBin} {labels : Std.HashMap Lbl Nat}
    {base : BitVec 64} {s : Arm.ArmState} {j d n m : Nat} {cond : Cond}
    {ctx : FnCtx} {ps ps' : PState} {lines suffix : List Line}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None) (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31)
    (hemit : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps = .ok (lines, ps'))
    (hslice : fa.lines.toList.drop j = lines ++ suffix) :
    execQSelect ⟨lineOffset fa.lines.toList j, (labels[·]?)⟩ d n m cond s =
      some (Arm.run (if Arm.ConditionHolds cond.bits s then 2 else 3) s) := by
  obtain ⟨_, _, _, _, he, _⟩ := nativeQSelect_encoded ⟨0, (labels[·]?)⟩ ctx ps d n m hd hn hm cond
  rw [hemit] at he
  obtain ⟨hls, _⟩ := Prod.mk.inj (Except.ok.inj he)
  rw [hls] at hslice
  have ha : fa.lines.toList[j]? = some (.ins (.bcondRel cond 12)) := by
    have hs := congrArg (·[0]?) hslice
    simpa [List.getElem?_drop] using hs
  have hb : fa.lines.toList[j + 1]? = some (.ins (.fpuMove128 (.v d) (.v m))) := by
    have hs := congrArg (·[1]?) hslice
    simpa [List.getElem?_drop] using hs
  have hc : fa.lines.toList[j + 2]? = some (.ins (.b .skip)) := by
    have hs := congrArg (·[2]?) hslice
    simpa [List.getElem?_drop] using hs
  have he : fa.lines.toList[j + 3]? = some (.ins (.fpuMove128 (.v d) (.v n))) := by
    have hs := congrArg (·[3]?) hslice
    simpa [List.getElem?_drop] using hs
  obtain ⟨hm4, _⟩ := FnAsm.layout_word h hl ha rfl
  let k := lineOffset fa.lines.toList j / 4
  have oa : lineOffset fa.lines.toList j = 4 * k := by dsimp [k]; omega
  have oa' := select_lineOffset_next ha
  have ob : lineOffset fa.lines.toList (j + 2) = lineOffset fa.lines.toList (j + 1) + 4 :=
    select_lineOffset_next hb
  have oc : lineOffset fa.lines.toList (j + 3) = lineOffset fa.lines.toList (j + 2) + 4 :=
    select_lineOffset_next hc
  rw [oa]
  exact execQSelect_layout_run h hl hsz hprog (by simpa only [oa] using hpc) herr hd hn hm
    ha hb hc he oa
    (by omega) (by omega) (by omega)

/-- Branch relaxation cannot rewrite the local displacement or skip in an
allocated Q select. The emitted slice is unchanged for every far-label map. -/
theorem qSelect_emission_stable {d n m : Nat} {cond : Cond} {ctx : FnCtx}
    {ps ps' : PState} {lines : List Line}
    (he : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps = .ok (lines, ps')) :
    (∀ far, relaxLines far lines = lines) ∧
    (∀ ps0, (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps0 = .ok (lines, ps0)) := by
  have heq : (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps =
      .ok ([.ins (.bcondRel cond 12), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b .skip),
        .ins (.fpuMove128 (.v d) (.v n))], ps) := rfl
  rw [heq] at he
  obtain ⟨he, _⟩ := Prod.mk.inj (Except.ok.inj he.symm)
  subst lines
  exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The laid-out slice realizes a checked allocation of the virtual select,
including word-for-word output, world, and frame preservation. -/
theorem os_qSelect_emitted {F : BitVec 64 → Prop} {fa : FnAsm} {bin : FnBin}
    {labels : Std.HashMap Lbl Nat} {base : BitVec 64} {j d n m : Nat} {cond : Cond}
    {c : CheckCtx} {wh : String} {ops : Array Operand} {regs : Array Reg} {i' : MInst}
    {s w w' : Arm.ArmState} {outs : List CV} {ctx : FnCtx} {ps ps' : PState}
    {lines suffix : List Line} {far : Lbl → Bool}
    (h : fa.layout = .ok bin) (hl : labelOffsets fa.lines = .ok labels)
    (hsz : 4 * bin.words.size ≤ 2 ^ 64) (hprog : s.program = bin.program base)
    (hpc : Arm.read_pc s = base + BitVec.ofNat 64 (lineOffset fa.lines.toList j))
    (herr : Arm.r .ERR s = .None) (halign : Arm.CheckSPAlignment s)
    (hemit : i'.lines ctx ps = .ok (lines, ps'))
    (hslice : fa.lines.toList.drop j = relaxLines far lines ++ suffix)
    (hops : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).operands = .ok ops)
    (hst : c.checkStatic wh ops (regs.map .reg) [] = .ok ())
    (hasg : (MInst.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond).assign regs = .ok i')
    (hw : SameWorld F s w)
    (hsem : qSelectSem (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) cond)
      (useVals ops regs s) w = some (outs, w', .next)) :
    let t := Arm.run (if Arm.ConditionHolds cond.bits s then 2 else 3) s
    SameWorld F t w' ∧ FrameKeep F s t ∧
      (∀ p ∈ defRegs ops regs outs, regVal t p.1.2 = p.2) ∧
      (∀ r, r.allocatable = true → (∀ p ∈ (ops.zip regs).toList, p.1.isDef = true → p.2 ≠ r) →
        regVal t r = regVal s r) := by
  let env : Env := ⟨lineOffset fa.lines.toList j, (labels[·]?)⟩
  obtain ⟨t, ht, htW, htF, htD, htR, _⟩ :=
    os_qSelect F env d n m cond c wh ops regs i' s w outs w' hops hst hasg hw halign herr hsem
  have hops' : ops = #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .float, .use, .early, .reg⟩,
      ⟨m, .float, .use, .early, .reg⟩] := Except.ok.inj hops.symm
  subst ops
  have ha := allocOk_of_checkStatic hst
  obtain ⟨rd, rn, rm, rfl⟩ := regs3 ha.size
  have hf := ha.fits
  simp [RegFits] at hf
  obtain ⟨⟨D, rfl, hD⟩, ⟨N, rfl, hN⟩, ⟨M, rfl, hM⟩⟩ := hf
  have hassign : i' = .vecCSel (.v D) (.v N) (.v M) cond := (Except.ok.inj hasg).symm
  subst i'
  have he := execQSelect_emitted_run h hl hsz hprog hpc herr (by omega : D ≤ 31)
    (by omega : N ≤ 31) (by omega : M ≤ 31) hemit
    (by simpa only [(qSelect_emission_stable hemit).1 far] using hslice)
  change execQSelect ⟨lineOffset fa.lines.toList j, (labels[·]?)⟩ D N M cond s = some t at ht
  rw [he] at ht
  cases Option.some.inj ht
  exact ⟨htW, htF, htD, fun r hr hnd => htR r hr hnd (by simp [MInst.clobbers])⟩

end Backend.Proof
