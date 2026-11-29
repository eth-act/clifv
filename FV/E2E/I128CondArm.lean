import FV.E2E.I128Cmp
import FV.Backend.Proof.RefinesInsts2

namespace E2E.I128Cond
open Backend Backend.Proof E2E.I128Cmp

def g (r : Gpr) : Reg := .x r.val

theorem gprBound (r : Gpr) : r.val ≤ 30 := by have := r.isLt; omega

def put (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.GPR (rn r)) v (nextPC s s)

theorem put_keeps (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Keeps s (put r v s) := by
  refine ⟨by simp [put, nextPC, Arm.ArmState.mem_w_eq_mem], fun f hp _ hc => ?_⟩
  have hr : f ≠ .GPR (rn r) := fun e => hc ⟨r, e⟩
  simp [put, nextPC, Arm.r_of_w_different hp, Arm.r_of_w_different hr]

theorem put_same (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) : xreg r.val (put r v s) = v := Arm.r_of_w_same

theorem put_other {r q : Gpr} (h : rn q ≠ rn r) (v : BitVec 64) (s : Arm.ArmState) :
    xreg q.val (put r v s) = xreg q.val s := by
  simp [xreg, put, nextPC, Arm.r_of_w_different, rn] at h ⊢
  exact fun he => False.elim (h he)

theorem put_cond (r : Gpr) (v : BitVec 64) (s : Arm.ArmState) (c : Cond) :
    Arm.ConditionHolds c.bits (put r v s) = Arm.ConditionHolds c.bits s := by
  have hr (f : Arm.PFlag) : Arm.read_flag f (put r v s) = Arm.read_flag f s := by
    simp only [Arm.read_flag, put, nextPC]
    rw [Arm.r_of_w_different (by simp), Arm.r_of_w_different (by simp)]
  unfold Arm.ConditionHolds
  simp only [hr]

theorem ins_put {env : Env} {i : Insn} {a : Arm.ArmInst} {s : Arm.ArmState} {r : Gpr} {v : BitVec 64}
    (enc : i.toArmInst env = .ok a) (exec : Arm.exec_inst a s = put r v s) :
    StepsOk env [.ins i] s (put r v s) :=
  stepsOne enc exec (by simp [put, nextPC, Arm.r_of_w_same, Arm.r_of_w_different])
    (by simp [put, nextPC, Arm.r_of_w_different])

theorem ins_flags {env : Env} {i : Insn} {a : Arm.ArmInst} {s : Arm.ArmState} {p : Arm.PState}
    (enc : i.toArmInst env = .ok a) (exec : Arm.exec_inst a s = withFlags s p) :
    StepsOk env [.ins i] s (withFlags s p) :=
  stepsOne enc exec (by simp [withFlags, nextPC, Arm.write_pstate, Arm.r_of_w_same, Arm.r_of_w_different])
    (by simp [withFlags, nextPC, Arm.write_pstate, Arm.r_of_w_different])

def orr (r : Gpr) : Insn := .aluRRR .orr true (g r) (.x 0) (.x 1)

theorem orr_steps (e : Env) (s : Arm.ArmState) (r : Gpr) :
    StepsOk e [.ins (orr r)] s (put r (xreg 0 s ||| xreg 1 s) s) := by
  let a : Arm.ArmInst := .DPR (.Logical_shifted_reg
    { sf := 1, opc := 1, shift := 0, N := 0, Rm := 1, imm6 := 0, Rn := 0, Rd := rn r })
  apply ins_put (a := a)
  · simp [a, orr, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR, Arm.ArmInst.norm,
      gprBound, ALUOp.addSub?, ALUOp.logic?, b1]
  · have hr : rn r ≠ 31#5 := ofNat5_ne31 (gprBound r)
    simp [a, Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, Arm.DPR.decode_op,
      Arm.DPR.exec_logical_shifted_reg_op, Arm.decode_shift, Arm.shift_reg, Arm.read_gpr_zr, Arm.read_gpr,
      Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, xreg, put, nextPC, hr]

def cmpImm (w : Bool) (r : Gpr) (k : Nat) : Insn := .aluImm12 .subS w .xzr (g r) ⟨k, false⟩

def cmpPS (w : Bool) (a : BitVec 64) (k : Nat) : Arm.PState :=
  if w then cmpFlags a (BitVec.ofNat 64 k) else cmpFlags (a.setWidth 32) (BitVec.ofNat 32 k)

theorem cmpImm_steps (e : Env) (s : Arm.ArmState) (w : Bool) (r : Gpr) (k : Nat) (hk : k < 4096) :
    StepsOk e [.ins (cmpImm w r k)] s (withFlags s (cmpPS w (xreg r.val s) k)) := by
  let a : Arm.ArmInst := .DPI (.Add_sub_imm
    { sf := b1 w, op := 1, S := 1, sh := 0, imm12 := BitVec.ofNat 12 k, Rn := rn r, Rd := 31 })
  apply ins_flags (a := a)
  · simp [a, cmpImm, g, rn, Insn.toArmInst, Insn.armFields, Reg.encZR, Reg.encSP, ALUOp.addSub?,
      Arm.ArmInst.norm, gprBound, uField, hk, b1]
  · have h64 : 0#52 ++ BitVec.ofNat 12 k = BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_shiftLeft,
        Nat.zero_or, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < 2^64 by omega)]
    cases w <;> simp [a, Arm.exec_inst, Arm.DPI.exec_add_sub_imm, Arm.read_gpr, Arm.write_gpr_zr,
      Arm.write_pc, Arm.read_pc, b1, h64, cmpPS, cmpFlags, withFlags, nextPC, xreg, rn,
      BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_not]

inductive Narrow where | byte | half
  deriving DecidableEq

def Narrow.width : Narrow → Nat | .byte => 8 | .half => 16

def Narrow.mask (n : Narrow) : Nat := 2^n.width - 1

def Narrow.val (n : Narrow) (s : BitVec 64) : BitVec 64 := (s.setWidth n.width).setWidth 64

def narrowAnd (n : Narrow) : Insn := .logicImm .and false (.x 2) (.x 0) n.mask

def narrowTest (n : Narrow) : Insn := .logicImm .andS false .xzr (.x 0) n.mask

private def andI (n : Narrow) (tst : Bool) : Arm.ArmInst :=
  .DPI (.Logical_imm
    { sf := 0, opc := if tst then 3 else 0, N := 0, immr := 0,
      imms := BitVec.ofNat 6 (n.width-1), Rn := 0, Rd := if tst then 31 else 2 })

private theorem and_mask (n : Narrow) (x : BitVec 64) :
    (x.setWidth 32 &&& BitVec.ofNat 32 n.mask).setWidth 64 = n.val x := by
  apply BitVec.eq_of_toNat_eq
  cases n <;>
    simp only [Narrow.val, Narrow.mask, Narrow.width, BitVec.toNat_setWidth, BitVec.toNat_and,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceSub, Nat.reduceMod]
  · change ((_ % 2^32 &&& (2^8 - 1)) % 2^64) = (_ % 2^8) % 2^64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^32)]
  · change ((_ % 2^32 &&& (2^16 - 1)) % 2^64) = (_ % 2^16) % 2^64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^32)]

private theorem and_masks (n : Narrow) :
    Arm.decode_bit_masks 0#1 (BitVec.ofNat 6 (n.width - 1)) 0#6 true 32 =
      some (BitVec.ofNat 32 n.mask, BitVec.ofNat 32 n.mask) := by cases n <;> decide +kernel

theorem narrow_and_steps (e : Env) (s : Arm.ArmState) (n : Narrow) :
    StepsOk e [.ins (narrowAnd n)] s (put 2 (n.val (xreg 0 s)) s) := by
  apply ins_put (a := andI n false)
  · cases n <;> rfl
  · have ha := and_mask n (xreg 0 s)
    simp [andI, Arm.exec_inst, Arm.DPI.exec_logical_imm, and_masks, Arm.DPI.decode_op,
      Arm.DPI.exec_logical_imm_op, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr, Arm.write_pc,
      Arm.read_pc, put, nextPC, rn, xreg, BitVec.zeroExtend_eq_setWidth] at ha ⊢
    rw [ha]

private theorem narrow_zero (n : Narrow) (x : BitVec 64) :
    (x.setWidth 32 &&& BitVec.ofNat 32 n.mask = 0#32) ↔ x.setWidth n.width = 0 := by
  have hx := (x.setWidth 32 &&& BitVec.ofNat 32 n.mask).isLt
  have hy := (x.setWidth n.width).isLt
  have hx' : (x.setWidth 32 &&& BitVec.ofNat 32 n.mask).toNat < 2^64 := by omega
  have hy' : (x.setWidth n.width).toNat < 2^64 :=
    Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) (by cases n <;> decide))
  have h' : ((x.setWidth 32 &&& BitVec.ofNat 32 n.mask).setWidth 64).toNat =
      ((x.setWidth n.width).setWidth 64).toNat := congrArg BitVec.toNat (and_mask n x)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h'
  constructor <;> intro he <;> apply BitVec.eq_of_toNat_eq
  · rw [he] at h'; simpa using h'.symm
  · rw [he] at h'; simpa using h'

theorem narrow_test_steps (e : Env) (s : Arm.ArmState) (n : Narrow) :
    ∃ t, StepsOk e [.ins (narrowTest n)] s t ∧ Keeps s t ∧
      (∀ r : Gpr, xreg r.val t = xreg r.val s) ∧
      Arm.ConditionHolds Cond.ne.bits t = Clif.Sem.truthy ((xreg 0 s).setWidth n.width) := by
  let a := (xreg 0 s).setWidth 32 &&& BitVec.ofNat 32 n.mask
  let p := Arm.DPI.update_logical_imm_pstate a
  let t := withFlags s p
  have h : StepsOk e [.ins (narrowTest n)] s t := by
    apply ins_flags (a := andI n true)
    · cases n <;> rfl
    · simp [andI, Arm.exec_inst, Arm.DPI.exec_logical_imm, and_masks, Arm.DPI.decode_op,
        Arm.DPI.exec_logical_imm_op, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr_zr,
        Arm.write_pc, Arm.read_pc, a, p, withFlags, nextPC, xreg]
  refine ⟨t, h, keeps_flags s p, flags_reg s p, ?_⟩
  rw [show t = Arm.write_pstate p (nextPC s s) from rfl, conditionHolds_write_pstate]
  have hz : a = 0#32 ↔ (xreg 0 s).setWidth n.width = 0 := narrow_zero ..
  simp [condOn, Cond.bits, Arm.BitVec.lsb, p, Arm.DPI.update_logical_imm_pstate, Arm.make_pstate,
    Arm.zero_flag_spec, Clif.Sem.truthy, hz, bne, beq_iff_eq]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, beq_iff_eq])

def csel (d x y : Gpr) (c : Cond) : Insn := .csel (g d) (g x) (g y) c

def maskSet (d : Gpr) : Insn := .csetm (g d) .ne

theorem csel_steps (e : Env) (s : Arm.ArmState) (d x y : Gpr) (c : Cond) :
    StepsOk e [.ins (csel d x y c)] s
      (put d (if Arm.ConditionHolds c.bits s then xreg x.val s else xreg y.val s) s) := by
  let a : Arm.ArmInst := .DPR (.Conditional_select
    { sf := 1, op := 0, S := 0, Rm := rn y, cond := c.bits, op2 := 0, Rn := rn x, Rd := rn d })
  apply ins_put (a := a)
  · simp [a, csel, g, rn, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, Reg.encZR, gprBound]
  · simp [a, Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr, Arm.read_gpr,
      Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, xreg, put, nextPC, rn,
      ofNat5_ne31 (gprBound d), ofNat5_ne31 (gprBound x), ofNat5_ne31 (gprBound y)]

theorem mask_steps (e : Env) (s : Arm.ArmState) (d : Gpr) :
    StepsOk e [.ins (maskSet d)] s
      (put d (Clif.Sem.bmask (if Arm.ConditionHolds Cond.ne.bits s then 1#1 else 0#1)) s) := by
  let a : Arm.ArmInst := .DPR (.Conditional_select
    { sf := 1, op := 1, S := 0, Rm := 31, cond := 0, op2 := 0, Rn := 31, Rd := rn d })
  apply ins_put (a := a)
  · simp [a, maskSet, g, rn, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, Cond.bits,
      Cond.invert, Reg.encZR, gprBound]
  · simp [a, Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr, Arm.write_gpr_zr,
      Arm.write_gpr, Arm.write_pc, Arm.read_pc, put, nextPC, rn, ofNat5_ne31 (gprBound d),
      Cond.bits, Arm.ConditionHolds, Arm.BitVec.lsb, Clif.Sem.bmask, Clif.Sem.truthy]

def copyHigh : Insn := .mov true (.x 0) (.x 1)

theorem copy_high_steps (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins copyHigh] s (put 0 (xreg 1 s) s) := by
  let a : Arm.ArmInst := .DPR (.Logical_shifted_reg
    { sf := 1, opc := 1, shift := 0, N := 0, Rm := 1, imm6 := 0, Rn := 31, Rd := 0 })
  apply ins_put (a := a) rfl
  simp [a, Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, Arm.DPR.decode_op,
    Arm.DPR.exec_logical_shifted_reg_op, Arm.decode_shift, Arm.shift_reg, Arm.read_gpr_zr, Arm.read_gpr,
    Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, xreg, put, nextPC, rn]

end E2E.I128Cond
