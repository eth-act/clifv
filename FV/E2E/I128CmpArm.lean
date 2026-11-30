import FV.E2E.I128CmpFlags
import FV.Arm.ProgramKeep
import FV.E2E.RegLevelFrame

namespace E2E.I128Cmp
open Backend Backend.Proof

abbrev Gpr := Fin 19
def rn (r : Gpr) : BitVec 5 := BitVec.ofNat 5 r.val
private def rg (r : Gpr) : Reg := .x r.val

def IsCaller (f : Arm.StateField) : Prop := ∃ r : Gpr, f = .GPR (rn r)

def Keeps (s u : Arm.ArmState) : Prop :=
  u.mem = s.mem ∧ ∀ f, f ≠ .PC → (∀ b, f ≠ .FLAG b) → ¬ IsCaller f → Arm.r f u = Arm.r f s

theorem Keeps.trans {s t u : Arm.ArmState} (h : Keeps s t) (g : Keeps t u) : Keeps s u :=
  ⟨g.1.trans h.1, fun f hp hb hr => (g.2 f hp hb hr).trans (h.2 f hp hb hr)⟩

def nextPC (s u : Arm.ArmState) : Arm.ArmState := Arm.w .PC (Arm.r .PC s + 4#64) u

theorem stepsOne {env : Env} {i : Insn} {a : Arm.ArmInst} {s u : Arm.ArmState}
    (hi : i.toArmInst env = .ok a) (he : Arm.exec_inst a s = u)
    (hp : Arm.r .PC u = Arm.r .PC s + 4#64) (herr : Arm.r .ERR u = Arm.r .ERR s) :
    StepsOk env [.ins i] s u := by
  rw [← he] at hp herr ⊢
  exact steps_cons hi hp herr (Arm.ProgKeep.exec_inst_program _ _) rfl

def withFlags (s : Arm.ArmState) (p : Arm.PState) : Arm.ArmState := Arm.write_pstate p (nextPC s s)

private theorem flags_keep {f : Arm.StateField} (h : ∀ b, f ≠ .FLAG b) (p : Arm.PState) (s : Arm.ArmState) :
    Arm.r f (Arm.write_pstate p s) = Arm.r f s := by
  simp [Arm.write_pstate, Arm.r_of_w_different, h]

private theorem cflag (p : Arm.PState) (s : Arm.ArmState) : Arm.read_flag .C (withFlags s p) = p.c := by
  simp [withFlags, Arm.write_pstate, Arm.read_flag, Arm.r_of_w_same, Arm.r_of_w_different]

theorem flags_pc (s : Arm.ArmState) (p : Arm.PState) :
    nextPC s (Arm.write_pstate p s) = withFlags s p := by
  unfold withFlags nextPC Arm.write_pstate
  rw [Arm.w_of_w_commute (fld1 := .PC) (fld2 := .FLAG _) (by simp),
    Arm.w_of_w_commute (fld1 := .PC) (fld2 := .FLAG _) (by simp),
    Arm.w_of_w_commute (fld1 := .PC) (fld2 := .FLAG _) (by simp),
    Arm.w_of_w_commute (fld1 := .PC) (fld2 := .FLAG _) (by simp)]

theorem keeps_flags (s : Arm.ArmState) (p : Arm.PState) : Keeps s (withFlags s p) := by
  refine ⟨?_, fun f hp hb _ => ?_⟩
  · simp [withFlags, nextPC, Arm.write_pstate, Arm.ArmState.mem_w_eq_mem]
  · simp [withFlags, flags_keep hb, nextPC, Arm.r_of_w_different hp]

theorem flags_reg (s : Arm.ArmState) (p : Arm.PState) (r : Gpr) :
    xreg r.val (withFlags s p) = xreg r.val s := by
  simp [withFlags, nextPC, xreg, flags_keep, Arm.r_of_w_different]

structure Registers where
  xl : Gpr
  xh : Gpr
  yl : Gpr
  yh : Gpr
  deriving DecidableEq

def Registers.swap (r : Registers) : Registers := ⟨r.yl, r.yh, r.xl, r.xh⟩
def Registers.arguments : Registers := ⟨0, 1, 2, 3⟩

def sub (x y : Gpr) : Insn := .aluRRR .subS true .xzr (rg x) (rg y)
def sbc (x y : Gpr) : Insn := .aluRRR .sbcS true .xzr (rg x) (rg y)
def ccmp (x y : Gpr) : Insn := .ccmp true (rg x) (rg y) ⟨false, false, false, false⟩ .eq

def flagsCode (eq : Bool) (r : Registers) : List Line :=
  [.ins (sub r.xl r.yl), .ins (if eq then ccmp r.xh r.yh else sbc r.xh r.yh)]

def flagsFor (cc : Clif.IntCC) (r : Registers) : List Line := flagsCode (eqChain cc) (if swapped cc then r.swap else r)

private def subsI (x y : Gpr) : Arm.ArmInst := .DPR (.Add_sub_shifted_reg {
  sf := 1, op := 1, S := 1, shift := 0, Rm := rn y, imm6 := 0, Rn := rn x, Rd := 31 })
private def sbcsI (x y : Gpr) : Arm.ArmInst := .DPR (.Add_sub_carry {
  sf := 1, op := 1, S := 1, Rm := rn y, Rn := rn x, Rd := 31 })
private def ccmpI (x y : Gpr) : Arm.ArmInst := .DPR (.Conditional_compare_reg {
  sf := 1, op := 1, S := 1, Rm := rn y, cond := 0, o2 := 0, Rn := rn x, o3 := 0, nzcv := 0 })

private theorem nr_le (r : Gpr) : r.val ≤ 30 := by have := r.isLt; omega
private theorem nr_ne (r : Gpr) : BitVec.ofNat 5 r.val ≠ 31#5 := ofNat5_ne31 (nr_le r)

private theorem sub_run (env : Env) (x y : Gpr) (s : Arm.ArmState) :
    StepsOk env [.ins (sub x y)] s (withFlags s (cmpFlags (xreg x.val s) (xreg y.val s))) := by
  apply stepsOne (a := subsI x y)
  · simp [sub, rg, rn, subsI, Insn.toArmInst, Insn.armFields, Reg.encZR, ALUOp.addSub?, Arm.ArmInst.norm,
      nr_le, b1]
  · simp [subsI, Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, Arm.write_gpr_zr, Arm.read_gpr_zr,
      Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift, Arm.shift_reg, cmpFlags, withFlags,
      nextPC, nr_ne, rn, xreg]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_same]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_different]

private theorem sbc_run (env : Env) (x y : Gpr) (s : Arm.ArmState) :
    StepsOk env [.ins (sbc x y)] s
      (withFlags s (borrowFlags (xreg x.val s) (xreg y.val s) (Arm.read_flag .C s))) := by
  apply stepsOne (a := sbcsI x y)
  · simp [sbc, rg, rn, sbcsI, Insn.toArmInst, Insn.armFields, Reg.encZR, Arm.ArmInst.norm,
      ALUOp.addSub?, ALUOp.logic?, nr_le, b1]
  · simp [sbcsI, Arm.exec_inst, Arm.DPR.exec_add_sub_carry, Arm.write_gpr_zr, Arm.read_gpr_zr,
      Arm.read_gpr, Arm.read_pc, Arm.write_pc, borrowFlags, withFlags, nextPC, nr_ne, rn, xreg]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_same]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_different]

private theorem ccmp_run (env : Env) (x y : Gpr) (s : Arm.ArmState) :
    StepsOk env [.ins (ccmp x y)] s
      (withFlags s (if Arm.ConditionHolds 0#4 s then cmpFlags (xreg x.val s) (xreg y.val s)
                    else Arm.make_pstate 0 0 0 0)) := by
  apply stepsOne (a := ccmpI x y)
  · simp [ccmp, rg, rn, ccmpI, Insn.toArmInst, Insn.armFields, Reg.encZR,
      Arm.ArmInst.norm, Cond.bits, NZCV.bits, nr_le, b1]
  · simp [ccmpI, Arm.exec_inst, Arm.DPR.exec_conditional_compare_reg, Arm.DPR.conditional_compare,
      Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.BitVec.lsb, cmpFlags,
      nr_ne, rn, xreg, ← flags_pc, nextPC, flags_keep]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_same]
  · simp [withFlags, nextPC, flags_keep, Arm.r_of_w_different]

/-- The actual two instructions preserve all GP inputs and compute the specified flags. -/
theorem flags_steps_preserve (env : Env) (eq : Bool) (r : Registers) (s : Arm.ArmState) :
    ∃ t, StepsOk env (flagsCode eq r) s t ∧ Keeps s t ∧
      (∀ g : Gpr, xreg g.val t = xreg g.val s) ∧
      ∀ c, Arm.ConditionHolds c t = condOn c (finalFlags eq
        (xreg r.xl.val s) (xreg r.xh.val s) (xreg r.yl.val s) (xreg r.yh.val s)) := by
  let ps := cmpFlags (xreg r.xl.val s) (xreg r.yl.val s)
  let u := withFlags s ps
  let qs := finalFlags eq (xreg r.xl.val s) (xreg r.xh.val s) (xreg r.yl.val s) (xreg r.yh.val s)
  let e := {env with pc := env.pc + 4}
  have h : StepsOk e [.ins (if eq then ccmp r.xh r.yh else sbc r.xh r.yh)] u (withFlags u qs) := by
    cases eq
    · simpa [qs, finalFlags, flags_reg, u, cflag, ps] using sbc_run e r.xh r.yh u
    · have hC : Arm.ConditionHolds 0#4 u = condOn Cond.eq.bits ps :=
        conditionHolds_write_pstate ..
      have he := ccmp_run e r.xh r.yh u
      rw [show xreg r.xh.val u = xreg r.xh.val s from flags_reg s ps r.xh,
        show xreg r.yh.val u = xreg r.yh.val s from flags_reg s ps r.yh, hC] at he
      exact he
  exact ⟨withFlags u qs, StepsOk.append (sub_run env r.xl r.yl s) h,
    (keeps_flags s ps).trans (keeps_flags u qs), fun g => (flags_reg u qs g).trans (flags_reg s ps g),
    fun c => conditionHolds_write_pstate c qs _⟩

theorem flags_steps (env : Env) (eq : Bool) (r : Registers) (s : Arm.ArmState) :
    ∃ t, StepsOk env (flagsCode eq r) s t ∧ Keeps s t ∧
      ∀ c, Arm.ConditionHolds c t = condOn c (finalFlags eq
        (xreg r.xl.val s) (xreg r.xh.val s) (xreg r.yl.val s) (xreg r.yh.val s)) := by
  obtain ⟨t, steps, keep, _, conds⟩ := flags_steps_preserve env eq r s
  exact ⟨t, steps, keep, conds⟩

private def aCset (c : Cond) (d : Gpr) : Arm.ArmInst := .DPR (.Conditional_select {
  sf := 1, op := 0, S := 0, Rm := 31, cond := c.invert.bits, op2 := 1, Rn := 31, Rd := rn d })

theorem cset_steps_into (env : Env) (cc : Clif.IntCC) (s : Arm.ArmState) (d : Gpr) :
    ∃ t, StepsOk env [.ins (.cset (.x d) (cond cc))] s t ∧ Keeps s t ∧
      xreg d t = if Arm.ConditionHolds (cond cc).bits s then 1#64 else 0#64 := by
  let c := cond cc
  let v := if Arm.ConditionHolds c.invert.bits s then 0#64 else 1#64
  let t := Arm.w (.GPR (rn d)) v (nextPC s s)
  have exec : Arm.exec_inst (aCset c d) s = t := by
    simp [t, v, aCset, Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr,
      Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, nextPC, Arm.BitVec.lsb, rn, nr_ne d]
  have enc : Insn.toArmInst env (.cset (.x d) c) = .ok (aCset c d) := by
    cases cc <;> simp [c, aCset, cond, Insn.toArmInst, Insn.armFields, Reg.encZR, nr_le d, rn,
      bind, Except.bind, pure, Except.pure] <;> rfl
  refine ⟨t, stepsOne enc exec ?_ ?_, ⟨?_, ?_⟩, ?_⟩
  · simp [t, nextPC, Arm.r_of_w_same, Arm.r_of_w_different]
  · simp [t, nextPC, Arm.r_of_w_different]
  · simp [t, nextPC, Arm.ArmState.mem_w_eq_mem]
  · intro f hp _ hn
    have hd : f ≠ .GPR (rn d) := fun e => hn ⟨d, e⟩
    simp [t, nextPC, Arm.r_of_w_different hp, Arm.r_of_w_different hd]
  · have h : xreg d t = v := Arm.r_of_w_same
    rw [h]
    cases cc <;> simp [v, c, cond, Cond.invert, Cond.bits, Arm.ConditionHolds, Arm.BitVec.lsb]

theorem cset_steps (env : Env) (cc : Clif.IntCC) (s : Arm.ArmState) :
    ∃ t, StepsOk env [.ins (.cset (.x 0) (cond cc))] s t ∧ Keeps s t ∧
      xreg 0 t = if Arm.ConditionHolds (cond cc).bits s then 1#64 else 0#64 :=
  cset_steps_into env cc s 0

def sub32 (x y : Gpr) : Insn := .aluRRR .subS false .xzr (rg x) (rg y)

theorem sub32_steps (env : Env) (x y : Gpr) (s : Arm.ArmState) :
    let flags := cmpFlags ((xreg x s).setWidth 32) ((xreg y s).setWidth 32)
    StepsOk env [.ins (sub32 x y)] s (withFlags s flags) := by
  let a : Arm.ArmInst := .DPR (.Add_sub_shifted_reg
    { sf := 0, op := 1, S := 1, shift := 0, Rm := rn y, imm6 := 0, Rn := rn x, Rd := 31 })
  apply stepsOne (a := a)
  · simp [sub32, rg, rn, a, Insn.toArmInst, Insn.armFields, Reg.encZR, ALUOp.addSub?,
      nr_le, b1, Arm.ArmInst.norm]
  · simp [a, Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, Arm.write_gpr_zr, Arm.read_gpr_zr,
      Arm.read_gpr, Arm.shift_reg, Arm.decode_shift, cmpFlags, Arm.read_pc, Arm.write_pc,
      withFlags, nextPC, nr_ne, rn, xreg]
  · simp [withFlags, nextPC, flags_keep (by simp : ∀ b, Arm.StateField.PC ≠ .FLAG b), Arm.r_of_w_same]
  · simp [withFlags, nextPC, flags_keep (by simp : ∀ b, Arm.StateField.ERR ≠ .FLAG b), Arm.r_of_w_different]

end E2E.I128Cmp
