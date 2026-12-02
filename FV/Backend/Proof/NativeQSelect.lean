import FV.Backend.Proof.RegallocCSem
import FV.Backend.Proof.Encode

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

/-- Execute the select diamond by fetching and decoding its four laid-out
words. The taken arm uses two machine steps; the other uses three. -/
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
  have da := (congrArg Except.toOption (qbranch_encoded env cond)).symm.trans hda
  have db := (congrArg Except.toOption (qmov_encoded {env with pc := env.pc + 4} d m hd hm)).symm.trans hdb
  have dc := (congrArg Except.toOption (qskip_encoded {env with pc := env.pc + 8})).symm.trans hdc
  have de := (congrArg Except.toOption (qmov_encoded {env with pc := env.pc + 12} d n hd hn)).symm.trans hde
  have first := Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ herr rfl ha da.symm
  have stepPC {pc : BitVec 64} {word : BitVec 32} {inst : Arm.ArmInst}
      (hf : Arm.fetch_inst pc s = some word) (hi : Arm.decode_raw_inst word = some inst) :
      Arm.stepi (Arm.w .PC pc s) = Arm.exec_inst inst (Arm.w .PC pc s) :=
    Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst _ pc word inst
      (by simpa only [Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC)] using herr)
      (by simp only [Arm.r_of_w_same])
      (by rwa [Arm.fetch_inst_of_w]) hi
  rw [execQSelect_ok env d n m hd hn hm]
  by_cases ht : Arm.ConditionHolds cond.bits s
  · simp only [ht, ite_true, Arm.run, first, qbranch_step]
    rw [stepPC he de.symm, qmov_step]
    simp [Arm.read_pc, Arm.r_of_w_same, Arm.r_of_w_different, BitVec.add_assoc,
      Arm.w_of_w_commute (fld1 := .SFP (rnum d)) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]
  · simp only [ht, Bool.false_eq_true, ite_false, Arm.run, first, qbranch_step]
    rw [stepPC hb db.symm, qmov_step]
    simp only [Arm.read_pc, Arm.r_of_w_same, BitVec.add_assoc,
      Arm.r_of_w_different (by simp : Arm.StateField.SFP (rnum m) ≠ .PC),
      show (4 + 4 : BitVec 64) = 8 by decide,
      Arm.w_of_w_commute (fld1 := .SFP (rnum d)) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]
    have hlast : Arm.stepi (Arm.w .PC (Arm.read_pc s + 8)
          (Arm.w (.SFP (rnum d)) (Arm.r (.SFP (rnum m)) s) s)) =
        Arm.exec_inst qskip (Arm.w .PC (Arm.read_pc s + 8)
          (Arm.w (.SFP (rnum d)) (Arm.r (.SFP (rnum m)) s) s)) :=
      Arm.stepi_eq_of_fetch_inst_of_decode_raw_inst _ (Arm.read_pc s + 8) _ _
        (by simpa only [Arm.r_of_w_different (by decide : Arm.StateField.ERR ≠ .PC),
          Arm.r_of_w_different (by simp : Arm.StateField.ERR ≠ .SFP (rnum d))] using herr)
        (by simp only [Arm.r_of_w_same])
        (by rwa [Arm.fetch_inst_of_w, Arm.fetch_inst_of_w]) dc.symm
    unfold Arm.read_pc at hlast
    rw [hlast, qskip_step]
    simp [Arm.read_pc, Arm.r_of_w_same, Arm.w_of_w_shadow, BitVec.add_assoc]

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

end Backend.Proof
