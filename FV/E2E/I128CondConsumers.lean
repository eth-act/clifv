import FV.E2E.I128CondArm

namespace E2E.I128Cond
open Backend Backend.Proof E2E.I128Cmp

/-- The full-width predicate and the unaffected ABI registers after the checked compare. -/
theorem flagsFor_steps (e : Env) (s : Arm.ArmState) (cc : Clif.IntCC) (r : Registers) :
    ∃ t, StepsOk e (flagsFor cc r) s t ∧ Keeps s t ∧
      (∀ q : Gpr, xreg q.val t = xreg q.val s) ∧
      Arm.ConditionHolds (cond cc).bits t = Clif.Sem.intcc cc
        (xreg r.xh.val s ++ xreg r.xl.val s) (xreg r.yh.val s ++ xreg r.yl.val s) := by
  let rs := if swapped cc then r.swap else r
  obtain ⟨t, ht, hk, hr, hf⟩ := flags_steps_preserve e (eqChain cc) rs s
  refine ⟨t, ht, hk, hr, ?_⟩
  have h := condition cc (xreg r.xl.val s) (xreg r.xh.val s) (xreg r.yl.val s) (xreg r.yh.val s)
  rw [hf]
  cases hs : swapped cc <;>
    simpa only [rs, hs, Bool.false_eq_true, ite_false, ite_true, Registers.swap] using h

def pairSelect (r : Registers) (c : Cond) : List Line :=
  [.ins (csel 0 r.xl r.yl c), .ins (csel 1 r.xh r.yh c)]

/-- Both words use the same flags; the first CSEL must not overwrite either high operand. -/
theorem pairSelect_steps (e : Env) (s : Arm.ArmState) (r : Registers) (c : Cond)
    (hiL : rn r.xh ≠ 0#5) (hiR : rn r.yh ≠ 0#5) :
    ∃ t, StepsOk e (pairSelect r c) s t ∧ Keeps s t ∧ xreg 1 t ++ xreg 0 t =
      (if Arm.ConditionHolds c.bits s then xreg r.xh.val s ++ xreg r.xl.val s
        else xreg r.yh.val s ++ xreg r.yl.val s) := by
  let b := Arm.ConditionHolds c.bits s
  let lo := if b then xreg r.xl.val s else xreg r.yl.val s
  let hi := if b then xreg r.xh.val s else xreg r.yh.val s
  let u := put 0 lo s
  let t := put 1 hi u
  have h1 : StepsOk e [.ins (csel 0 r.xl r.yl c)] s u := csel_steps e s 0 r.xl r.yl c
  have h2 := csel_steps {e with pc := e.pc + 4} u 1 r.xh r.yh c
  rw [put_cond 0 lo s c, put_other (r := 0) hiL, put_other (r := 0) hiR] at h2
  refine ⟨t, StepsOk.append h1 h2, (put_keeps 0 lo s).trans (put_keeps 1 hi u), ?_⟩
  have h0 : xreg 0 t = lo := (put_other (q := 0) (by decide) hi u).trans (put_same 0 lo s)
  have h1' : xreg 1 t = hi := put_same 1 hi u
  rw [h0, h1']
  change hi ++ lo = (if b then _ else _ : BitVec 128)
  dsimp only [hi, lo]
  cases b <;> rfl

private def movI (d r : Gpr) : Arm.ArmInst := .DPR (.Logical_shifted_reg
  { sf := 1, opc := 1, shift := 0, N := 0, Rm := rn r, imm6 := 0, Rn := 31, Rd := rn d })

def movReg (d r : Gpr) : Insn := .mov true (g d) (g r)

theorem movReg_steps (e : Env) (s : Arm.ArmState) (d r : Gpr) :
    StepsOk e [.ins (movReg d r)] s (put d (xreg r.val s) s) := by
  apply ins_put (a := movI d r)
  · simp [movI, movReg, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR,
      Arm.ArmInst.norm, gprBound, b1]
  · simp [movI, Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, Arm.DPR.decode_op,
      Arm.DPR.exec_logical_shifted_reg_op, Arm.decode_shift, Arm.shift_reg, Arm.read_gpr_zr,
      Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, xreg, put, nextPC, rn,
      ofNat5_ne31 (gprBound d), ofNat5_ne31 (gprBound r)]

def movWZ (d : Gpr) (k : Nat) : Insn := .movWide .movZ false (g d) ⟨k, 0⟩

theorem movWZ_steps (e : Env) (s : Arm.ArmState) (d : Gpr) (k : Nat) (hk : k < 65536) :
    StepsOk e [.ins (movWZ d k)] s (put d (BitVec.ofNat 64 k) s) := by
  let a : Arm.ArmInst := .DPI (.Move_wide_imm
    { sf := 0, opc := 2, hw := 0, imm16 := BitVec.ofNat 16 k, Rd := rn d })
  apply ins_put (a := a)
  · simp [a, movWZ, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR, Arm.ArmInst.norm,
      gprBound, uField, hk, b1]
  · have hs : k < 2^32 := by omega
    have hb : k < 2^64 := by omega
    have h : Arm.BitVec.partInstall 0 16 (BitVec.ofNat 16 k) (0#32) = BitVec.ofNat 32 k := by
      apply BitVec.eq_of_toNat_eq
      simp [Arm.BitVec.partInstall, BitVec.toNat_append, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hs]
    have hw : (BitVec.ofNat 32 k).setWidth 64 = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hb]
    simp [a, Arm.exec_inst, Arm.DPI.exec_move_wide_imm, Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc,
      Arm.read_pc, put, nextPC, rn, ofNat5_ne31 (gprBound d), h, BitVec.zeroExtend_eq_setWidth, hw]
    rw [Arm.w_of_w_commute (by simp : Arm.StateField.PC ≠ .GPR (BitVec.ofNat 5 d.val))]

def csetInt (d : Gpr) (cc : Clif.IntCC) : Insn := .cset (g d) (cond cc)

theorem csetInt_steps (e : Env) (s : Arm.ArmState) (d : Gpr) (cc : Clif.IntCC) :
    StepsOk e [.ins (csetInt d cc)] s (put d (if Arm.ConditionHolds (cond cc).bits s then 1#64 else 0#64) s) := by
  let a : Arm.ArmInst := .DPR (.Conditional_select
    { sf := 1, op := 0, S := 0, Rm := 31, cond := (cond cc).invert.bits, op2 := 1, Rn := 31, Rd := rn d })
  apply ins_put (a := a)
  · cases cc <;> simp [a, csetInt, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR, Arm.ArmInst.norm,
      gprBound, I128Cmp.cond, Cond.invert, Cond.bits, b1]
  · have he : Arm.exec_inst a s =
        put d (if Arm.ConditionHolds (cond cc).invert.bits s then 0#64 else 1#64) s := by
      simp [a, Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr,
        Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, Arm.BitVec.lsb, rn,
        ofNat5_ne31 (gprBound d), put, nextPC]
    rw [he]
    congr 1
    cases cc <;> simp [I128Cmp.cond, Cond.invert, Cond.bits, Arm.ConditionHolds, Arm.BitVec.lsb]

end E2E.I128Cond
