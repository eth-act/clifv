import FV.E2E.I128ShiftOps
import FV.Backend.Proof.RegallocMem

namespace E2E.I128Shift

open Backend Backend.Proof

private theorem Gpr.bound (a : Gpr) : a.val ≤ 30 := by have := a.isLt; omega

private theorem Gpr.enc (a : Gpr) : (Reg.x a).encZR = .ok a.bits := by
  simp [Reg.encZR, a.bound, pure, Except.pure, Gpr.bits]

private theorem Gpr.encSp (a : Gpr) : (Reg.x a).encSP = .ok a.bits := by
  simp [Reg.encSP, a.bound, pure, Except.pure, Gpr.bits]

private theorem Gpr.neZr (a : Gpr) : a.bits ≠ 31#5 := ofNat5_ne31 a.bound

private theorem Gpr.read (a : Gpr) (w : Nat) (s : Arm.ArmState) :
    Arm.read_gpr_zr w a.bits s = (xreg a s).setWidth w := by
  unfold Arm.read_gpr_zr
  rw [ite_eq_left a.neZr]
  rfl

private def Src.bits (a : Src) : BitVec 5 := a.elim 31 Gpr.bits

private theorem Src.enc (a : Src) : a.reg.encZR = .ok a.bits := by
  cases a with | none => rfl | some a => exact a.enc

private theorem Src.read (a : Src) (s : Arm.ArmState) : Arm.read_gpr_zr 64 a.bits s = a.eval s := by
  cases a with | none => rfl | some a => simpa [Src.bits, Src.eval] using a.read 64 s

private theorem Src.readWidth (a : Src) (w : Nat) (s : Arm.ArmState) :
    Arm.read_gpr_zr w a.bits s = (a.eval s).setWidth w := by
  cases a with
  | none => simp [Src.bits, Src.eval, Arm.read_gpr_zr]
  | some a => exact a.read w s

private theorem pc_comm (d : Gpr) (v pc : BitVec 64) (s : Arm.ArmState) :
    Arm.w (.GPR d.bits) v (Arm.w .PC pc s) = Arm.w .PC pc (Arm.w (.GPR d.bits) v s) :=
  Arm.w_of_w_commute (by simp)

private theorem shift_amount (wide : Bool) (x : BitVec 64) :
    (BitVec.ofInt 6 ((x.setWidth (Sz wide)).toInt % (Sz wide))).toNat = x.toNat % Sz wide := by
  cases wide <;>
    simp only [Sz, Bool.false_eq_true, ite_false, ite_true, BitVec.toNat_ofInt,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth, Nat.reducePow] <;>
    split <;> omega

private theorem shift_amount32 (x : BitVec 64) :
    (((x.toNat : Int).bmod 4294967296 % 32) % 64).toNat = x.toNat % 32 := by
  have h := shift_amount false x
  change (BitVec.ofInt 6 ((x.setWidth 32).toInt % 32)).toNat = x.toNat % 32 at h
  simpa [BitVec.toNat_ofInt] using h

private theorem shift_amount64 (x : BitVec 64) : (x.toInt % 64).toNat = x.toNat % 64 := by
  have h := shift_amount true x
  change (BitVec.ofInt 6 (x.toInt % 64)).toNat = x.toNat % 64 at h
  rw [BitVec.toNat_ofInt] at h
  change (x.toInt % 64 % 64).toNat = _ at h
  omega

private def varInst (op : Op) (w : Bool) (d n m : Gpr) : Arm.Data_processing_two_source_cls :=
  { sf := b1 w, S := 0, opcode := (match op with | .left => 8 | .right => 9 | .signed => 10),
    Rm := m.bits, Rn := n.bits, Rd := d.bits }

private theorem exec_var (op : Op) (w : Bool) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.shift op w d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.shift op w d n m).effect s).step s := by
  refine ⟨.DPR (.Data_processing_two_source (varInst op w d n m)), ?_, ?_⟩
  · cases op <;> cases w <;>
      simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, Op.alu, varInst,
        ALUOp.addSub?, ALUOp.logic?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_data_processing_two_source (varInst op w d n m) s = _
    cases op <;> cases w <;>
      simp (config := {decide := true}) [Arm.DPR.exec_data_processing_two_source, varInst,
        Arm.DPR.exec_data_processing_shift, Arm.shift_reg, Arm.decode_shift, Arm.read_pc,
        Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Gpr.read, Ins.effect, Effect.step,
        shiftWord, Op.eval, Op.shift, Sz, b1] <;>
      (first | rw [shift_amount32] | rw [shift_amount64]) <;> rfl

private theorem zeroShift {w : Nat} (x : BitVec w) : Arm.shift_reg x (Arm.decode_shift 0#2) 0#6 = x := by
  change x <<< (0 : Nat) = x
  exact BitVec.shiftLeft_zero x

private theorem exec_bor (w : Bool) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.bor w d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.bor w d n m).effect s).step s := by
  let i : Arm.Logical_shifted_reg_cls :=
    { sf := b1 w, opc := 1, shift := 0, N := 0, Rm := m.bits, imm6 := 0, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Logical_shifted_reg i), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, i,
      ALUOp.addSub?, ALUOp.logic?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_logical_shifted_reg i s = _
    cases w <;> simp (config := {decide := true}) [Arm.DPR.exec_logical_shifted_reg, i, zeroShift,
      Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.write_gpr_zr,
      Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr, Gpr.read, pc_comm, Ins.effect, Effect.step,
      orWord, Sz, b1] <;> rfl

private theorem exec_compl (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.compl d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.compl d n).effect s).step s := by
  let i : Arm.Logical_shifted_reg_cls :=
    { sf := 0, opc := 1, shift := 0, N := 1, Rm := n.bits, imm6 := 0, Rn := 31, Rd := d.bits }
  refine ⟨.DPR (.Logical_shifted_reg i), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, i,
      ALUOp.addSub?, ALUOp.logic?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_logical_shifted_reg i s = _
    have zr : Arm.read_gpr_zr 32 (31#5) s = 0 := rfl
    simp (config := {decide := true}) [Arm.DPR.exec_logical_shifted_reg, i, Arm.shift_reg,
      Arm.decode_shift, Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.write_gpr_zr,
      Arm.write_gpr, Arm.write_pc, Arm.read_pc, Gpr.read, d.neZr, pc_comm, Ins.effect,
      Effect.step, complWord, zr]

private theorem exec_select (d : Gpr) (n m : Src) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.select d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.select d n m).effect s).step s := by
  let i : Arm.Conditional_select_cls :=
    { sf := 1, op := 0, S := 0, Rm := m.bits, cond := 1, op2 := 0, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Conditional_select i), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, i,
      bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_conditional_select i s = _
    have hc : Arm.ConditionHolds 1#4 s = neqFlag s := by
      change (!decide (Arm.r (.FLAG .Z) s = 1#1)) = (_ == 0#1)
      generalize Arm.r (.FLAG .Z) s = z
      rcases BitVec.eq_zero_or_eq_one z with rfl | rfl <;> rfl
    simp (config := {decide := true}) [Arm.DPR.exec_conditional_select, i, hc, Arm.write_gpr_zr,
      Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr, Src.read, pc_comm, Ins.effect, Effect.step]

private theorem exec_test6 (n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.test6 n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.test6 n).effect s).step s := by
  have enc : bitmaskEnc? true 64 = some (1#1, 58#6, 0#6) := by rfl
  have dec : Arm.decode_bit_masks 1#1 0#6 58#6 true 64 = some (64#64, 127#64) := by decide +kernel
  let a : Arm.Logical_imm_cls :=
    { sf := 1, opc := 3, N := 1, immr := 58, imms := 0, Rn := n.bits, Rd := 31 }
  refine ⟨.DPI (.Logical_imm a), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, n.enc, enc, a, ALUOp.logic?,
      bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPI.exec_logical_imm a s = _
    simp (config := {decide := true}) [Arm.DPI.exec_logical_imm, a, dec, Arm.DPI.decode_op,
      Arm.DPI.exec_logical_imm_op, Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Gpr.read,
      Ins.effect, Effect.step]

private theorem mask_eq (m : Mask) (a : BitVec 64) :
    ((a.setWidth 32) &&& BitVec.ofNat 32 m.value).setWidth 64 = m.eval a := by
  cases m <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [Mask.value, Mask.bits, Mask.eval, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub, Nat.reduceMod]
  · rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show (15 : Nat) = 2 ^ 4 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; omega

private theorem exec_mask (m : Mask) (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.mask m d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.mask m d n).effect s).step s := by
  let i : BitVec 6 := if m = .low3 then 2 else 3
  have enc : bitmaskEnc? false m.value = some (0#1, 0#6, i) := by cases m <;> rfl
  have dec : Arm.decode_bit_masks 0#1 i 0#6 true 32 =
      some (BitVec.ofNat 32 m.value, BitVec.ofNat 32 m.value) := by
    cases m <;> decide +kernel
  let a : Arm.Logical_imm_cls :=
    { sf := 0, opc := 0, N := 0, immr := 0, imms := i, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPI (.Logical_imm a), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.encSp, n.enc, enc, a, ALUOp.logic?,
      bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPI.exec_logical_imm a s = _
    simp (config := {decide := true}) [Arm.DPI.exec_logical_imm, a, dec, Arm.DPI.decode_op,
      Arm.DPI.exec_logical_imm_op, Arm.read_pc, Arm.write_pc, Arm.write_gpr, Gpr.read, pc_comm,
      Ins.effect, Effect.step, -BitVec.setWidth_and, mask_eq]

private theorem ext_eq (op : Ext) (a : BitVec 64) (hw : op.wide = false) :
    (bfmVal op.bfm (a.setWidth 32) 0 (op.bits - 1)).setWidth 64 = op.eval a := by
  cases op <;>
    simp [bfmVal, Ext.bfm, Ext.bits, Ext.signed, Ext.eval, Sz, Ext.wide,
      BitVec.setWidth_setWidth_of_le] at hw ⊢
private theorem exec_ext (op : Ext) (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.extend op d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.extend op d n).effect s).step s := by
  by_cases hw : op.wide = true
  · have e : op = .s32 := by cases op <;> simp_all [Ext.wide]
    subst op
    let j : Arm.Bitfield_cls :=
      { sf := 1, opc := 0, N := 1, immr := 0, imms := 31, Rn := n.bits, Rd := d.bits }
    refine ⟨.DPI (.Bitfield j), ?_, ?_⟩
    · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, j, Ext.bfm,
        Ext.signed, Ext.wide, Ext.bits, bind, Except.bind, pure, Except.pure] <;> rfl
    · refine (exec_bfm64 0#2 (.inl rfl) 0 31 (by decide) (by decide) n.bits d.bits s).trans ?_
      simp [Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr,
        Gpr.read, Ins.effect, Effect.step, Ext.eval, Ext.signed, Ext.bits, Sz, Ext.wide, bfmVal]
  · have hw' : op.wide = false := Bool.eq_false_iff.mpr hw
    let opc : BitVec 2 := if op.signed then 0 else 2
    let b := op.bits - 1
    let j : Arm.Bitfield_cls :=
      { sf := 0, opc, N := 0, immr := 0, imms := BitVec.ofNat 6 b, Rn := n.bits, Rd := d.bits }
    refine ⟨.DPI (.Bitfield j), ?_, ?_⟩
    · cases op <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, j, b, opc,
        Ext.bfm, Ext.signed, Ext.bits, Ext.wide, bind, Except.bind, pure, Except.pure] at hw' ⊢ <;> rfl
    · refine (exec_bfm32 opc (by cases op <;> decide) 0 b (by decide)
        (by cases op <;> simp_all [b, Ext.wide, Ext.bits]) n.bits d.bits s).trans ?_
      have h : (if opc = 0#2 then BfmOp.sBfm else .uBfm) = op.bfm := by cases op <;> rfl
      rw [h]
      simp [Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr,
        Gpr.read, Ins.effect, Effect.step, b, ext_eq op _ hw']

private theorem fixed_eq (op : Fixed) (a : BitVec 64) :
    (match op with
    | .shl1 => bfmVal .uBfm a 63 62
    | .shr1 => bfmVal .uBfm a 1 63
    | .sign => bfmVal .sBfm a 63 63) = op.eval a := by
  cases op <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi
  · change ((a.setWidth 63).setWidth 64 <<< (1 : Nat)).getLsbD i = _
    simp only [Fixed.eval, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true,
      Bool.true_and, show i - 1 < 64 by omega, show i - 1 < 63 by omega]
  · change (((a >>> (1 : Nat)).setWidth 63).setWidth 64).getLsbD i = _
    by_cases h : i < 63
    · simp only [Fixed.eval, BitVec.getLsbD_setWidth, hi, h, decide_true, Bool.true_and]
    · simp only [Fixed.eval, BitVec.getLsbD_setWidth, hi, h, decide_true, decide_false,
        Bool.true_and, Bool.false_and, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_of_ge a _ (show 64 ≤ 1 + i by omega)]
  · change (((a >>> (63 : Nat)).setWidth 1).signExtend 64).getLsbD i = (a.sshiftRight 63).getLsbD i
    have idx : 63 + i < 64 ↔ i = 0 := by omega
    simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, hi, decide_true,
      Bool.true_and, show ¬ 64 ≤ i by omega, decide_false, Bool.not_false,
      BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Nat.reduceSub, Nat.add_zero, idx]
    by_cases e : i = 0
    · subst i; rfl
    · simp only [e, ite_false, show ¬ i < 1 by omega, show 0 < 1 by decide, decide_true, Bool.true_and]

private theorem exec_fixed (op : Fixed) (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.fixed op d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.fixed op d n).effect s).step s := by
  let opc : BitVec 2 := if op = .sign then 0 else 2
  let r := if op = .shr1 then 1 else 63
  let m := if op = .shl1 then 62 else 63
  let j : Arm.Bitfield_cls :=
    { sf := 1, opc, N := 1, immr := BitVec.ofNat 6 r, imms := BitVec.ofNat 6 m,
      Rn := n.bits, Rd := d.bits }
  refine ⟨.DPI (.Bitfield j), ?_, ?_⟩
  · cases op <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, j, m, r, opc,
      Fixed.kind, Fixed.count, bind, Except.bind, pure, Except.pure] <;> rfl
  · refine (exec_bfm64 opc (by cases op <;> decide) r m (by cases op <;> decide)
      (by cases op <;> decide) n.bits d.bits s).trans ?_
    have h : bfmVal (if opc = 0#2 then .sBfm else .uBfm) (xreg n s) r m = op.eval (xreg n s) := by
      cases op
      · exact fixed_eq .shl1 _
      · exact fixed_eq .shr1 _
      · exact fixed_eq .sign _
    simp [Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr,
      Gpr.read, Ins.effect, Effect.step, h]

private theorem exec_ror (w : Bool) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.ror w d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.ror w d n m).effect s).step s := by
  let j : Arm.Data_processing_two_source_cls :=
    { sf := b1 w, S := 0, opcode := 11, Rm := m.bits, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Data_processing_two_source j), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, j,
      ALUOp.addSub?, ALUOp.logic?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_data_processing_two_source j s = _
    cases w <;>
      simp (config := {decide := true}) [Arm.DPR.exec_data_processing_two_source, j,
        Arm.DPR.exec_data_processing_shift, Arm.shift_reg, Arm.decode_shift, Arm.read_pc,
        Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Gpr.read, Ins.effect, Effect.step,
        rorWord, Sz, b1] <;>
      (first | rw [shift_amount32] | rw [shift_amount64]) <;> simp

private theorem exec_sub (w : Bool) (d : Gpr) (n : Src) (m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.sub w d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.sub w d n m).effect s).step s := by
  let j : Arm.Add_sub_shifted_reg_cls :=
    { sf := b1 w, op := 1, S := 0, shift := 0, imm6 := 0, Rm := m.bits, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Add_sub_shifted_reg j), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, j,
      ALUOp.addSub?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_add_sub_shifted_reg j s = _
    cases w <;>
      simp (config := {decide := true}) [Arm.DPR.exec_add_sub_shifted_reg, j, zeroShift,
        Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Src.readWidth,
        Gpr.read, pc_comm, Ins.effect, Effect.step, subWord, Sz, b1]
    · exact congrArg (fun v : BitVec 32 =>
        Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d.bits) (v.setWidth 64) s)) (awc_sub _ _)
    · exact congrArg (fun v : BitVec 64 =>
        Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d.bits) v s)) (awc_sub _ _)

private theorem exec_subWidth (m : Mask) (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.subWidth m d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.subWidth m d n).effect s).step s := by
  let k := BitVec.ofNat 12 (2 ^ m.bits)
  let j : Arm.Add_sub_imm_cls :=
    { sf := 0, op := 1, S := 0, sh := 0, imm12 := k, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPI (.Add_sub_imm j), ?_, ?_⟩
  · cases m <;>
      simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.encSp, n.encSp, j, k, Mask.bits,
        ALUOp.addSub?, uField, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPI.exec_add_sub_imm j s = _
    have c : (~~~(0#52 ++ k)).setWidth 32 = ~~~((widthWord m).setWidth 32) := by
      cases m <;> decide
    have hr : Arm.read_gpr 32 n.bits s = (xreg n s).setWidth 32 := rfl
    simp (config := {decide := true}) [Arm.DPI.exec_add_sub_imm, j, hr, c, awc_sub, Arm.read_pc,
      Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, pc_comm, Ins.effect, Effect.step,
      subWord, Sz, BitVec.zeroExtend] <;> rfl

theorem Ins.exec (i : Ins) (env : Env) (s : Arm.ArmState) :
    ∃ a, i.asm.toArmInst env = .ok a ∧ Arm.exec_inst a s = (i.effect s).step s := by
  cases i with
  | shift op w d n m => exact exec_var op w d n m env s
  | fixed op d n => exact exec_fixed op d n env s
  | mask op d n => exact exec_mask op d n env s
  | extend op d n => exact exec_ext op d n env s
  | compl d n => exact exec_compl d n env s
  | bor w d n m => exact exec_bor w d n m env s
  | ror w d n m => exact exec_ror w d n m env s
  | sub w d n m => exact exec_sub w d n m env s
  | subWidth m d n => exact exec_subWidth m d n env s
  | c128 d => exact exec_movz env d.bound (by decide : 128 < 2 ^ 16) s
  | test6 n => exact exec_test6 n env s
  | select d n m => exact exec_select d n m env s

end E2E.I128Shift
