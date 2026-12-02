import FV.Backend.Proof.RegallocCSem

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

end Backend.Proof
