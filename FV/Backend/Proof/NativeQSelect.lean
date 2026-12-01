import FV.Backend.Proof.RegallocOperands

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

private theorem qbranch_encoded (env : Env) (l : Lbl) (cond : Cond)
    (h : env.rel l = .ok 12) : (Insn.bcond cond l).toArmInst env = .ok (qbranch cond) := by
  simp [Insn.toArmInst, Insn.armFields, Env.pcRel, h, qbranch,
    pure, Except.pure, bind, Except.bind]
  rfl

private theorem qskip_encoded (env : Env) (l : Lbl) (h : env.rel l = .ok 8) :
    (Insn.b l).toArmInst env = .ok qskip := by
  simp [Insn.toArmInst, Insn.armFields, Env.pcRel, h, qskip,
    pure, Except.pure, bind, Except.bind]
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
    let yes := Lbl.loop ps.aloop
    let out := Lbl.loop (ps.aloop + 1)
    env.lbl yes = some (env.pc + 12) → env.lbl out = some (env.pc + 16) →
    ∃ a b c e,
      (MInst.vecCSel (.v d) (.v n) (.v m) cond).lines ctx ps =
        .ok ([.ins (.bcond cond yes), .ins (.fpuMove128 (.v d) (.v m)), .ins (.b out),
          .label yes, .ins (.fpuMove128 (.v d) (.v n)), .label out], { ps with aloop := ps.aloop + 2 }) ∧
      (Insn.bcond cond yes).toArmInst env = .ok a ∧
      (Insn.fpuMove128 (.v d) (.v m)).toArmInst {env with pc := env.pc + 4} = .ok b ∧
      (Insn.b out).toArmInst {env with pc := env.pc + 8} = .ok c ∧
      (Insn.fpuMove128 (.v d) (.v n)).toArmInst {env with pc := env.pc + 12} = .ok e ∧
      ∀ s : Arm.ArmState,
        (let t := Arm.exec_inst a s
         if Arm.read_pc t = Arm.read_pc s + 12 then Arm.exec_inst e t
         else Arm.exec_inst c (Arm.exec_inst b t)) =
          Arm.w .PC (Arm.read_pc s + 16)
            (Arm.w (.SFP (rnum d)) (if Arm.ConditionHolds cond.bits s
              then Arm.r (.SFP (rnum n)) s else Arm.r (.SFP (rnum m)) s) s) := by
  intro yes out hy ho
  have hyes : env.rel yes = .ok 12 := by
    simp only [Env.rel, yes, Env.target, hy]
    congr 1
    omega
  have hout : ({env with pc := env.pc + 8} : Env).rel out = .ok 8 := by
    simp only [Env.rel, out, Env.target, ho]
    congr 1
    omega
  refine ⟨_, _, _, _, rfl, qbranch_encoded env yes cond hyes, qmov_encoded _ d m hd hm,
    qskip_encoded _ out hout, qmov_encoded _ d n hd hn, ?_⟩
  intro s
  exact nativeQSelect_step s (rnum d) (rnum n) (rnum m) cond

end Backend.Proof
