import FV.E2E.I128ClsBits
import FV.E2E.I128WideUnaryArm

namespace E2E.I128WideUnary
open Backend Backend.Proof E2E.I128Cmp E2E.I128Cond

private def cls (d n : I128Cmp.Gpr) : Insn := .bitRR .cls true (g d) (g n)
private def xnor : Insn := .aluRRR .eorNot true (.x 7) (.x 1) (.x 0)
private def lsr : Insn := .shiftImm .lsr true (.x 9) (.x 7) 63
private def madd : Insn := (I128Count.Instr.madd 11 3 9 9).asm
private def cmp : Insn := .aluImm12 .subS true .xzr (.x 5) ⟨63, false⟩
private def sel : Insn := .csel (.x 14) (.x 11) .xzr .eq
private def add : Insn := .aluRRR .add true (.x 0) (.x 14) (.x 5)

def clsBody : List Line := [cls 3 0, cls 5 1, xnor, lsr, madd, cmp, sel, add, clearHi].map (fun i => .ins i)

private theorem cls_step (e : Env) (s : Arm.ArmState) (d n : I128Cmp.Gpr) :
    StepsOk e [.ins (cls d n)] s (put d (scalarCls (xreg n s)) s) := by
  let ai : Arm.ArmInst := .DPR (.Data_processing_one_source
    { sf := 1, S := 0, opcode2 := 0, opcode := 5, Rn := rn n, Rd := rn d })
  apply ins_put (a := ai)
  · simp [ai, cls, g, rn, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, Reg.encZR, gprBound, b1]
  · have hd : BitVec.ofNat 5 d.val ≠ 31#5 := ofNat5_ne31 (gprBound d)
    have hn : BitVec.ofNat 5 n.val ≠ 31#5 := ofNat5_ne31 (gprBound n)
    simp (config := {decide := true}) [ai, Arm.exec_inst, Arm.DPR.exec_data_processing_one_source,
      Arm.DPR.exec_data_processing_clz_cls, Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.read_gpr_zr,
      Arm.read_gpr, Arm.write_gpr, hd, hn, rn, xreg, put, nextPC, scalarCls,
      Arm.w_of_w_commute (by simp : Arm.StateField.PC ≠ .GPR (BitVec.ofNat 5 d.val))]

private theorem xnor_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins xnor] s (put 7 (xreg 1 s ^^^ ~~~xreg 0 s) s) := by
  apply ins_put (a := .DPR (.Logical_shifted_reg
    { sf := 1, opc := 2, shift := 0, N := 1, Rm := 0, imm6 := 0, Rn := 1, Rd := 7 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg,
    Arm.DPR.exec_logical_shifted_reg_op, Arm.DPR.decode_op, Arm.read_gpr_zr, Arm.write_gpr_zr,
    Arm.read_gpr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift, Arm.shift_reg, xreg, put, nextPC, rn] <;> rfl

private theorem lsr_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins lsr] s (put 9 (xreg 7 s >>> (63 : Nat)) s) := by
  apply ins_put (a := .DPI (.Bitfield { sf := 1, opc := 2, N := 1, immr := 63, imms := 63, Rn := 7, Rd := 9 })) rfl
  refine (exec_bfm64 2#2 (.inr rfl) 63 63 (by decide) (by decide) 7#5 9#5 s).trans ?_
  have sh (x : BitVec 64) : ((x >>> (63 : Nat)).setWidth 1).setWidth 64 = x >>> (63 : Nat) := by
    apply BitVec.eq_of_toNat_eq
    have ht := BitVec.toNat_ushiftRight_lt x 63 (by decide)
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ht,
      Nat.mod_eq_of_lt (x >>> (63 : Nat)).isLt]
  simp (config := {decide := true}) [Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.read_gpr_zr,
    Arm.read_gpr, Arm.write_gpr, put, nextPC, bfmVal, rn, xreg, sh,
    Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 9#5)] <;> rfl

private theorem madd_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins madd] s (put 11 (xreg 3 s * xreg 9 s + xreg 9 s) s) := by
  obtain ⟨_, enc, ex⟩ := (I128Count.Instr.madd 11 3 9 9).exec e s
  apply ins_put enc
  exact ex.trans (Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 11#5))

private theorem cmp_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins cmp] s (withFlags s (cmpFlags (xreg 5 s) 63#64)) := by
  apply ins_flags (a := .DPI (.Add_sub_imm
    { sf := 1, op := 1, S := 1, sh := 0, imm12 := 63, Rn := 5, Rd := 31 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPI.exec_add_sub_imm, Arm.read_gpr,
    Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, cmpFlags, xreg, withFlags, nextPC]

private theorem sel_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins sel] s (put 14 (if Arm.ConditionHolds Cond.eq.bits s then xreg 11 s else 0) s) := by
  apply ins_put (a := .DPR (.Conditional_select
    { sf := 1, op := 0, S := 0, Rm := 31, cond := 0, op2 := 0, Rn := 11, Rd := 14 })) rfl
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr,
    Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, xreg, put, nextPC, rn, Cond.bits] <;> rfl

private theorem add_step (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins add] s (put 0 (xreg 14 s + xreg 5 s) s) := by
  apply ins_put (a := .DPR (.Add_sub_shifted_reg
    { sf := 1, op := 0, S := 0, shift := 0, Rm := 5, imm6 := 0, Rn := 14, Rd := 0 })) rfl
  have awc : (Arm.AddWithCarry (Arm.r (.GPR 14#5) s) (Arm.r (.GPR 5#5) s) 0#1).1 =
      Arm.r (.GPR 14#5) s + Arm.r (.GPR 5#5) s := by simp [Arm.fst_AddWithCarry_eq_add]
  simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, Arm.read_gpr_zr,
    Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift, Arm.shift_reg,
    put, nextPC, rn, xreg, awc]

theorem clsBody_steps (e : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk e clsBody s t ∧ I128Cmp.KeepsAbi s t ∧
      xreg 1 t ++ xreg 0 t = Clif.Sem.cls (xreg 1 s ++ xreg 0 s) := by
  let hi := xreg 1 s; let lo := xreg 0 s
  let hl := scalarCls hi; let ll := scalarCls lo
  let xn := hi ^^^ ~~~lo; let sm := signMatch hi lo
  let m := ll * sm + sm
  let chosen := if hl = 63#64 then m else 0
  let a := put 3 ll s
  let b := put 5 hl a
  let c := put 7 xn b
  let d := put 9 sm c
  let f := put 11 m d
  let flags := cmpFlags hl 63#64
  let g := withFlags f flags
  let h := put 14 chosen g
  let k := put 0 (chosen + hl) h
  let t := put 1 0 k
  have ha : StepsOk e [.ins (cls 3 0)] s a := cls_step e s 3 0
  have hb : StepsOk {e with pc := e.pc + 4} [.ins (cls 5 1)] a b := by
    have hr : xreg 1 a = hi := put_other (r := 3) (q := 1) (by decide) _ s
    have ht := cls_step {e with pc := e.pc + 4} a 5 1
    change StepsOk _ _ a (put 5 (scalarCls (xreg 1 a)) a) at ht
    rw [hr] at ht
    exact ht
  have hc : StepsOk {e with pc := e.pc + 8} [.ins xnor] b c := by
    have h0 : xreg 0 b = lo := (put_other (r := 5) (q := 0) (by decide) _ _).trans (put_other (r := 3) (q := 0) (by decide) _ _)
    have h1 : xreg 1 b = hi := (put_other (r := 5) (q := 1) (by decide) _ _).trans (put_other (r := 3) (q := 1) (by decide) _ _)
    simpa [c, xn, h0, h1] using xnor_step {e with pc := e.pc + 8} b
  have hd : StepsOk {e with pc := e.pc + 12} [.ins lsr] c d := by
    have hr : xreg 7 c = xn := put_same 7 _ _
    simpa only [d, sm, signMatch, hr, xn] using lsr_step {e with pc := e.pc + 12} c
  have hf : StepsOk {e with pc := e.pc + 16} [.ins madd] d f := by
    have h3 : xreg 3 d = ll := (put_other (r := 9) (q := 3) (by decide) _ _).trans
      ((put_other (r := 7) (q := 3) (by decide) _ _).trans
        ((put_other (r := 5) (q := 3) (by decide) _ _).trans (put_same 3 _ _)))
    simpa [f, m, h3, show xreg 9 d = sm from put_same 9 _ _] using madd_step {e with pc := e.pc + 16} d
  have h5 : xreg 5 f = hl := (put_other (r := 11) (q := 5) (by decide) _ _).trans
    ((put_other (r := 9) (q := 5) (by decide) _ _).trans
      ((put_other (r := 7) (q := 5) (by decide) _ _).trans (put_same 5 _ _)))
  have hg : StepsOk {e with pc := e.pc + 20} [.ins cmp] f g := by
    simpa [g, flags, h5] using cmp_step {e with pc := e.pc + 20} f
  have heq : Arm.ConditionHolds Cond.eq.bits g = (hl == 63#64) :=
    (conditionHolds_write_pstate ..).trans (condOn_cmp_64 .eq hl 63#64)
  have hh : StepsOk {e with pc := e.pc + 24} [.ins sel] g h := by
    have h11 : xreg 11 g = m := (flags_reg f flags 11).trans (put_same 11 _ _)
    simpa [h, chosen, heq, h11, beq_iff_eq] using sel_step {e with pc := e.pc + 24} g
  have hk : StepsOk {e with pc := e.pc + 28} [.ins add] h k := by
    have hp : xreg 5 h = hl := (put_other (r := 14) (q := 5) (by decide) _ _).trans ((flags_reg ..).trans h5)
    simpa [k, show xreg 14 h = chosen from put_same 14 _ _, hp] using add_step {e with pc := e.pc + 28} h
  have ht : StepsOk {e with pc := e.pc + 32} [.ins clearHi] k t := clearHi_steps _ k
  have chain : StepsOk e clsBody s t := by
    unfold clsBody
    exact StepsOk.append ha (StepsOk.append hb (StepsOk.append (by simpa [Nat.add_assoc] using hc)
      (StepsOk.append (by simpa [Nat.add_assoc] using hd) (StepsOk.append (by simpa [Nat.add_assoc] using hf)
      (StepsOk.append (by simpa [Nat.add_assoc] using hg) (StepsOk.append (by simpa [Nat.add_assoc] using hh)
      (StepsOk.append (by simpa [Nat.add_assoc] using hk) (by simpa [Nat.add_assoc] using ht))))))))
  have safe : Keeps s t :=
    (put_keeps 3 _ s).trans ((put_keeps 5 _ a).trans ((put_keeps 7 _ b).trans ((put_keeps 9 _ c).trans
      ((put_keeps 11 _ d).trans ((keeps_flags f flags).trans
      ((put_keeps 14 _ g).trans ((put_keeps 0 _ h).trans (put_keeps 1 _ k))))))))
  refine ⟨t, chain, safe.abi, ?_⟩
  rw [show xreg 1 t = 0 from put_same 1 0 k, show xreg 0 t = chosen + hl from
    (put_other (r := 1) (q := 0) (by decide) _ _).trans (put_same 0 _ _)]
  exact nativeCls_eq hi lo

end E2E.I128WideUnary
