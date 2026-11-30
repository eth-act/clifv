import FV.E2E.I128ArithExpr
import FV.Backend.Proof.RegallocMem
import FV.Backend.Proof.RefinesInsts2

namespace E2E.I128Arith

open Backend Backend.Proof

private def AddSub.lowAlu : AddSub → ALUOp
  | .add => .addS | .sub => .subS

private def AddSub.highAlu (set : Bool) : AddSub → ALUOp
  | .add => if set then .adcS else .adc
  | .sub => if set then .sbcS else .sbc

private def OverflowCond.arm : OverflowCond → Cond
  | .carry => .hs
  | .borrow => .lo
  | .signed => .vs

inductive Ins where
  | low (op : AddSub) (d x y : Gpr)
  | high (op : AddSub) (set : Bool) (d x y : Gpr)
  | sign (d n : Gpr)
  | movWide (neg : Bool) (d : Gpr) (c : Fin 65536) (i : Fin 4)
  | movKeep (d : Gpr) (c : Fin 65536) (i : Fin 4)
  | mulHigh (signed : Bool) (d n m : Gpr)
  | madd (d n m : Gpr) (a : Option Gpr)
  | move (d n : Gpr)
  | complement (d n : Gpr)
  | xor (d n m : Gpr)
  | cset (cond : OverflowCond) (d : Gpr)

def Ins.asm : Ins → Insn
  | .low op d n m => .aluRRR op.lowAlu true (.x d) (.x n) (.x m)
  | .high op set d n m => .aluRRR (op.highAlu set) true (.x d) (.x n) (.x m)
  | .sign d n => .shiftImm .asr true (.x d) (.x n) 63
  | .movWide neg d c i => .movWide (if neg then .movN else .movZ) true (.x d) ⟨c, i⟩
  | .movKeep d c i => .movk true (.x d) ⟨c, i⟩
  | .mulHigh signed d n m => .aluRRR (if signed then .sMulH else .uMulH) true (.x d) (.x n) (.x m)
  | .madd d n m a => .aluRRRR .mAdd true (.x d) (.x n) (.x m) (a.elim .xzr (fun r => .x r))
  | .move d n => .mov true (.x d) (.x n)
  | .complement d n => .aluRRR .orrNot true (.x d) .xzr (.x n)
  | .xor d n m => .aluRRR .eor true (.x d) (.x n) (.x m)
  | .cset cond d => .cset (.x d) cond.arm

private def bounded (size n : Nat) : Option (Fin size) := if h : n < size then some ⟨n, h⟩ else none

private def accumulator : Reg → Option (Option Gpr)
  | .xzr => some none
  | .x n => (bounded 18 n).map some
  | _ => none

private def recognize : Insn → Option Ins
  | .aluRRR .addS true (.x d) (.x n) (.x m) => return .low .add (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .subS true (.x d) (.x n) (.x m) => return .low .sub (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .adc true (.x d) (.x n) (.x m) => return .high .add false (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .sbc true (.x d) (.x n) (.x m) => return .high .sub false (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .adcS true (.x d) (.x n) (.x m) => return .high .add true (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .sbcS true (.x d) (.x n) (.x m) => return .high .sub true (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .shiftImm .asr true (.x d) (.x n) 63 => return .sign (← bounded 18 d) (← bounded 18 n)
  | .movWide .movZ true (.x d) ⟨c, i⟩ => return .movWide false (← bounded 18 d) (← bounded 65536 c) (← bounded 4 i)
  | .movWide .movN true (.x d) ⟨c, i⟩ => return .movWide true (← bounded 18 d) (← bounded 65536 c) (← bounded 4 i)
  | .movk true (.x d) ⟨c, i⟩ => return .movKeep (← bounded 18 d) (← bounded 65536 c) (← bounded 4 i)
  | .aluRRR .uMulH true (.x d) (.x n) (.x m) => return .mulHigh false (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRR .sMulH true (.x d) (.x n) (.x m) => return .mulHigh true (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .aluRRRR .mAdd true (.x d) (.x n) (.x m) a =>
    return .madd (← bounded 18 d) (← bounded 18 n) (← bounded 18 m) (← accumulator a)
  | .mov true (.x d) (.x n) => return .move (← bounded 18 d) (← bounded 18 n)
  | .aluRRR .orrNot true (.x d) .xzr (.x n) => return .complement (← bounded 18 d) (← bounded 18 n)
  | .aluRRR .eor true (.x d) (.x n) (.x m) => return .xor (← bounded 18 d) (← bounded 18 n) (← bounded 18 m)
  | .cset (.x d) .hs => return .cset .carry (← bounded 18 d)
  | .cset (.x d) .lo => return .cset .borrow (← bounded 18 d)
  | .cset (.x d) .vs => return .cset .signed (← bounded 18 d)
  | _ => none

def Ins.decode (i : Insn) : Option { op : Ins // i = op.asm } := do
  let op ← recognize i
  if h : i = op.asm then some ⟨op, h⟩ else none

structure Effect where
  dest : Gpr
  value : BitVec 64
  flags : Option Arm.PState := none

def Effect.step (e : Effect) (s : Arm.ArmState) : Arm.ArmState :=
  let next := Arm.w .PC (Arm.r .PC s + 4) s
  let next := e.flags.elim next (Arm.write_pstate · next)
  Arm.w (.GPR e.dest.bits) e.value next

def carry (s : Arm.ArmState) : BitVec 1 := Arm.r (.FLAG .C) s
def overflowBit (s : Arm.ArmState) : BitVec 1 := Arm.r (.FLAG .V) s

def OverflowCond.read (cond : OverflowCond) (s : Arm.ArmState) : Bool :=
  cond.test (Arm.make_pstate 0 0 (I128Arith.carry s) (overflowBit s))

def Ins.effect (s : Arm.ArmState) : Ins → Effect
  | .low op d x y => let q := op.low (xreg x s) (xreg y s); ⟨d, q.1, some q.2⟩
  | .high op set d x y =>
    let q := op.awc (xreg x s) (xreg y s) (carry s)
    ⟨d, q.1, if set then some q.2 else none⟩
  | .sign d n => ⟨d, (xreg n s).sshiftRight 63, none⟩
  | i@(.movWide _ d _ _) => ⟨d, LoadConstant.lcVal i.asm 0, none⟩
  | i@(.movKeep d _ _) => ⟨d, LoadConstant.lcVal i.asm (xreg d s), none⟩
  | .mulHigh signed d n m => ⟨d, mulHi signed (xreg n s) (xreg m s), none⟩
  | .madd d n m a => ⟨d, xreg n s * xreg m s + a.elim 0 (fun r => xreg r s), none⟩
  | .move d n => ⟨d, xreg n s, none⟩
  | .complement d n => ⟨d, ~~~(xreg n s), none⟩
  | .xor d n m => ⟨d, xreg n s ^^^ xreg m s, none⟩
  | .cset cond d => ⟨d, if cond.read s then 1 else 0, none⟩

private theorem Gpr.bound (a : Gpr) : a.val ≤ 30 := by have := a.isLt; omega

private theorem Gpr.enc (a : Gpr) : (Reg.x a).encZR = .ok a.bits := by
  simp [Reg.encZR, a.bound, pure, Except.pure, Gpr.bits]

private theorem Gpr.neZr (a : Gpr) : a.bits ≠ 31#5 := ofNat5_ne31 a.bound

private theorem Gpr.read (a : Gpr) (s : Arm.ArmState) : Arm.read_gpr_zr 64 a.bits s = xreg a s := by
  unfold Arm.read_gpr_zr
  rw [ite_eq_left a.neZr]
  exact BitVec.setWidth_eq _

private theorem zeroShift (x : BitVec 64) : Arm.shift_reg x (Arm.decode_shift 0#2) 0#6 = x := by
  change x <<< (0 : Nat) = x
  exact BitVec.shiftLeft_zero x

private theorem pc_comm (d : Gpr) (v pc : BitVec 64) (s : Arm.ArmState) :
    Arm.w (.GPR d.bits) v (Arm.w .PC pc s) = Arm.w .PC pc (Arm.w (.GPR d.bits) v s) :=
  Arm.w_of_w_commute (by simp)

private theorem exec_low (op : AddSub) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.low op d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.low op d n m).effect s).step s := by
  let j : Arm.Add_sub_shifted_reg_cls :=
    { sf := 1, op := op.initial, S := 1, shift := 0, imm6 := 0, Rm := m.bits, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Add_sub_shifted_reg j), ?_, ?_⟩
  · cases op <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, j,
      AddSub.lowAlu, AddSub.initial, ALUOp.addSub?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_add_sub_shifted_reg j s = _
    cases op <;> simp (config := {decide := true}) [Arm.DPR.exec_add_sub_shifted_reg, j, zeroShift,
      Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Gpr.read,
      Ins.effect, Effect.step, AddSub.low, AddSub.awc, AddSub.initial, AddSub.operand] <;> rfl

private theorem exec_high (op : AddSub) (set : Bool) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.high op set d n m).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.high op set d n m).effect s).step s := by
  let j : Arm.Add_sub_carry_cls :=
    { sf := 1, op := op.initial, S := b1 set, Rm := m.bits, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Add_sub_carry j), ?_, ?_⟩
  · cases op <;> cases set <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, j,
      AddSub.highAlu, AddSub.initial, ALUOp.addSub?, ALUOp.logic?, bind, Except.bind, pure, Except.pure] <;> rfl
  · change Arm.DPR.exec_add_sub_carry j s = _
    cases op <;> cases set <;> simp (config := {decide := true}) [Arm.DPR.exec_add_sub_carry, j,
      Arm.read_pc, Arm.write_pc, Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Gpr.read, Arm.read_flag,
      Ins.effect, Effect.step, AddSub.awc, AddSub.initial, AddSub.operand, carry] <;> rfl

private theorem sign_eq (a : BitVec 64) : bfmVal .sBfm a 63 63 = a.sshiftRight 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((a >>> (63 : Nat)).setWidth 1).signExtend 64).getLsbD i = (a.sshiftRight 63).getLsbD i
  have idx : 63 + i < 64 ↔ i = 0 := by omega
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, hi, decide_true,
    Bool.true_and, show ¬ 64 ≤ i by omega, decide_false, Bool.not_false,
    BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Nat.reduceSub, Nat.add_zero, idx]
  by_cases e : i = 0
  · subst i; rfl
  · simp only [e, ite_false, show ¬ i < 1 by omega, show 0 < 1 by decide, decide_true, Bool.true_and]

private theorem exec_sign (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ a, (Ins.sign d n).asm.toArmInst env = .ok a ∧
      Arm.exec_inst a s = ((Ins.sign d n).effect s).step s := by
  let j : Arm.Bitfield_cls := { sf := 1, opc := 0, N := 1, immr := 63, imms := 63, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPI (.Bitfield j), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, j, bind, Except.bind, pure, Except.pure] <;> rfl
  · refine (exec_bfm64 0#2 (.inl rfl) 63 63 (by decide) (by decide) n.bits d.bits s).trans ?_
    simp (config := {decide := true}) [Arm.write_gpr_zr, Arm.write_gpr, Arm.write_pc, Arm.read_pc, d.neZr,
      Gpr.read, Ins.effect, Effect.step, sign_eq, pc_comm] <;> rfl

private theorem exec_mulHigh (signed : Bool) (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ i, (Ins.mulHigh signed d n m).asm.toArmInst env = .ok i ∧
      Arm.exec_inst i s = ((Ins.mulHigh signed d n m).effect s).step s := by
  let j : Arm.Data_processing_three_source_cls :=
    { sf := 1, op54 := 0, op31 := if signed then 2 else 6, Rm := m.bits, o0 := 0, Ra := 31,
      Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Data_processing_three_source j), ?_, ?_⟩
  · cases signed <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc,
      j, bind, Except.bind, pure, Except.pure] <;> rfl
  · have h : Arm.exec_inst (.DPR (.Data_processing_three_source j)) s =
        Arm.DPR.exec_data_processing_mulh (!signed) j s := by cases signed <;> rfl
    rw [h]
    cases signed <;> simp [Arm.DPR.exec_data_processing_mulh, j, Arm.write_gpr_zr, Arm.write_gpr,
      Arm.read_pc, d.neZr, Gpr.read, Ins.effect, Effect.step, mulHi, extWord, pc_comm, BitVec.zeroExtend] <;> rfl

private theorem exec_madd (d n m : Gpr) (a : Option Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ i, (Ins.madd d n m a).asm.toArmInst env = .ok i ∧
      Arm.exec_inst i s = ((Ins.madd d n m a).effect s).step s := by
  let ab := a.elim 31 Gpr.bits
  let j : Arm.Data_processing_three_source_cls :=
    { sf := 1, op54 := 0, op31 := 0, Rm := m.bits, o0 := 0, Ra := ab, Rn := n.bits, Rd := d.bits }
  have ha : (a.elim .xzr (fun r => Reg.x r)).encZR = .ok ab := by
    cases a with
    | none => rfl
    | some r => exact r.enc
  have hr : Arm.read_gpr_zr 64 ab s = a.elim 0 (fun r => xreg r s) := by
    cases a with
    | none => rfl
    | some r => exact r.read s
  refine ⟨.DPR (.Data_processing_three_source j), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, ha, j, bind, Except.bind, pure,
      Except.pure] <;> rfl
  · change Arm.DPR.exec_data_processing_madd j s = _
    simp only [Arm.DPR.exec_data_processing_madd, j]
    change Arm.w .PC _ (Arm.write_gpr_zr 64 d.bits
      (Arm.read_gpr_zr 64 ab s + Arm.read_gpr_zr 64 n.bits s * Arm.read_gpr_zr 64 m.bits s) s) = _
    simp [Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, d.neZr, Gpr.read, hr, Ins.effect, Effect.step,
      pc_comm, BitVec.add_comm]

private theorem exec_move_or_complement (complement : Bool) (d n : Gpr) (env : Env) (s : Arm.ArmState) :
    let op := if complement then Ins.complement d n else Ins.move d n
    ∃ i, op.asm.toArmInst env = .ok i ∧ Arm.exec_inst i s = (op.effect s).step s := by
  let j : Arm.Logical_shifted_reg_cls :=
    { sf := 1, opc := 1, shift := 0, N := if complement then 1 else 0,
      Rm := n.bits, imm6 := 0, Rn := 31, Rd := d.bits }
  refine ⟨.DPR (.Logical_shifted_reg j), ?_, ?_⟩
  · cases complement <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, j, bind, Except.bind,
      pure, Except.pure] <;> rfl
  · have hd : BitVec.ofNat 5 d.val ≠ 31#5 := d.neZr
    have hn : BitVec.ofNat 5 n.val ≠ 31#5 := n.neZr
    cases complement <;> simp [j, Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, Arm.DPR.exec_logical_shifted_reg_op,
      Arm.DPR.decode_op, Arm.read_gpr_zr, Arm.write_gpr_zr, Arm.read_gpr, Arm.write_gpr,
      hd, hn, Arm.decode_shift, Arm.shift_reg, Arm.read_pc, Arm.write_pc, Ins.effect,
      Effect.step, xreg, Gpr.bits]

private theorem exec_xor (d n m : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ i, (Ins.xor d n m).asm.toArmInst env = .ok i ∧ Arm.exec_inst i s = ((Ins.xor d n m).effect s).step s := by
  let j : Arm.Logical_shifted_reg_cls :=
    { sf := 1, opc := 2, shift := 0, N := 0, Rm := m.bits, imm6 := 0, Rn := n.bits, Rd := d.bits }
  refine ⟨.DPR (.Logical_shifted_reg j), ?_, ?_⟩
  · simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, m.enc, j, bind, Except.bind,
      pure, Except.pure] <;> rfl
  · have hd : BitVec.ofNat 5 d.val ≠ 31#5 := d.neZr
    have hn : BitVec.ofNat 5 n.val ≠ 31#5 := n.neZr
    have hm : BitVec.ofNat 5 m.val ≠ 31#5 := m.neZr
    simp (config := {decide := true}) [Arm.exec_inst, Arm.DPR.exec_logical_shifted_reg, j,
      Arm.DPR.decode_op, Arm.DPR.exec_logical_shifted_reg_op, Arm.write_gpr_zr,
      Arm.write_gpr, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift,
      Arm.shift_reg, hd, hn, hm, xreg, Gpr.bits, Ins.effect, Effect.step]

private theorem exec_cset (cond : OverflowCond) (d : Gpr) (env : Env) (s : Arm.ArmState) :
    ∃ i, (Ins.cset cond d).asm.toArmInst env = .ok i ∧ Arm.exec_inst i s = ((Ins.cset cond d).effect s).step s := by
  let j : Arm.Conditional_select_cls :=
    { sf := 1, op := 0, S := 0, Rm := 31, cond := cond.arm.invert.bits, op2 := 1, Rn := 31, Rd := d.bits }
  refine ⟨.DPR (.Conditional_select j), ?_, ?_⟩
  · cases cond <;> simp [Ins.asm, Insn.toArmInst, Insn.armFields, d.enc, j, OverflowCond.arm,
      bind, Except.bind, pure, Except.pure] <;> rfl
  · have h : Arm.ConditionHolds cond.arm.invert.bits s = !cond.read s := by
      have h₁ : ∀ a : BitVec 1, decide (a = 1#1) = (a == 1#1) := by decide
      have h₂ : ∀ a : BitVec 1, decide (a = 1#1) = !(a == 0#1) := by decide
      cases cond <;> simp (config := {decide := true}) [OverflowCond.arm, Cond.invert, Cond.bits,
        OverflowCond.read, OverflowCond.test, Arm.ConditionHolds, Arm.make_pstate, Arm.read_flag, carry, overflowBit]
      all_goals first | exact h₁ _ | exact h₂ _
    change Arm.DPR.exec_conditional_select j s = _
    simp (config := {decide := true}) [Arm.DPR.exec_conditional_select, j, h, Arm.BitVec.lsb, Arm.read_gpr_zr,
      Arm.write_gpr_zr, Arm.write_gpr, d.neZr, Arm.read_pc, Arm.write_pc, Ins.effect, Effect.step]
    cases cond.read s <;> rfl

theorem Ins.exec (i : Ins) (env : Env) (s : Arm.ArmState) :
    ∃ a, i.asm.toArmInst env = .ok a ∧ Arm.exec_inst a s = (i.effect s).step s := by
  cases i with
  | low op d n m => exact exec_low op d n m env s
  | high op set d n m => exact exec_high op set d n m env s
  | sign d n => exact exec_sign d n env s
  | movWide neg d c i =>
    let op : MoveWideOp := if neg then .movN else .movZ
    have hop : op = .movZ ∨ op = .movN := by cases neg; exact .inl rfl; exact .inr rfl
    obtain ⟨ai, he, hs⟩ := LoadConstant.exec_movWide d.bound c.isLt op hop true i.isLt env
    refine ⟨ai, he, (hs s).trans ?_⟩
    cases neg <;> exact (pc_comm d _ _ s).symm
  | movKeep d c i =>
    obtain ⟨ai, he, hs⟩ := LoadConstant.exec_movk' d.bound c.isLt true i.isLt env
    exact ⟨ai, he, (hs s).trans (pc_comm d _ _ s).symm⟩
  | mulHigh signed d n m => exact exec_mulHigh signed d n m env s
  | madd d n m a => exact exec_madd d n m a env s
  | move d n => exact exec_move_or_complement false d n env s
  | complement d n => exact exec_move_or_complement true d n env s
  | xor d n m => exact exec_xor d n m env s
  | cset cond d => exact exec_cset cond d env s

end E2E.I128Arith
