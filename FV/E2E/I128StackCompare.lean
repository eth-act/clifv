import FV.E2E.I128StackPair
import FV.Backend.Proof.IselSemCmp

namespace E2E.I128Stack
open Backend Backend.Proof

def cmp (lo : Nat) : Insn := .aluRRR .subS true .xzr (.x 0) (.x lo)
def ccmp (hi : Nat) : Insn := .ccmp true (.x 1) (.x hi) ⟨false, false, false, false⟩ .eq
def cset : Insn := .cset (.x 0) .eq

def compareCode (lo hi : Nat) : List Line := [.ins (cmp lo), .ins (ccmp hi), .ins cset]

private def cmpI (lo : Nat) : Arm.ArmInst := .DPR (.Add_sub_shifted_reg {
  sf := 1, op := 1, S := 1, shift := 0, Rm := rnum lo, imm6 := 0, Rn := 0, Rd := 31 })
private def ccmpI (hi : Nat) : Arm.ArmInst := .DPR (.Conditional_compare_reg {
  sf := 1, op := 1, S := 1, Rm := rnum hi, cond := 0, o2 := 0, Rn := 1, o3 := 0, nzcv := 0 })
private def csetI : Arm.ArmInst := .DPR (.Conditional_select {
  sf := 1, op := 0, S := 0, Rm := 31, cond := 1, op2 := 1, Rn := 31, Rd := 0 })

private theorem enc_cmp (env : Env) {lo : Nat} (h : Small lo) : (cmp lo).toArmInst env = .ok (cmpI lo) := by
  have h' : lo ≤ 30 := by have := h.2; omega
  simp [cmp, cmpI, Insn.toArmInst, Insn.armFields, Reg.encZR, ALUOp.addSub?, Arm.ArmInst.norm,
    h', b1, rnum, uField]

private theorem enc_ccmp (env : Env) {hi : Nat} (h : Small hi) : (ccmp hi).toArmInst env = .ok (ccmpI hi) := by
  have h' : hi ≤ 30 := by have := h.2; omega
  simp [ccmp, ccmpI, Insn.toArmInst, Insn.armFields, Reg.encZR, Arm.ArmInst.norm, Cond.bits, h', b1, rnum, NZCV.bits]

private def pcAdvance (s t : Arm.ArmState) : Arm.ArmState := Arm.w .PC (Arm.r .PC s + 4#64) t
private def flags (s : Arm.ArmState) (x : BitVec 64) : Arm.ArmState := Arm.write_pstate (cmpFlags x x) s

private theorem flags_mem (s : Arm.ArmState) (x : BitVec 64) : (flags s x).mem = s.mem := by
  simp [flags, Arm.write_pstate, Arm.ArmState.mem_w_eq_mem]

private theorem flags_keep {f : Arm.StateField} (hf : ∀ b, f ≠ .FLAG b) (s : Arm.ArmState) (x : BitVec 64) :
    Arm.r f (flags s x) = Arm.r f s := by
  simp [flags, Arm.write_pstate, Arm.r_of_w_different, hf]

private theorem flags_eq (s : Arm.ArmState) (x : BitVec 64) : Arm.ConditionHolds 0#4 (flags s x) = true := by
  rw [flags, conditionHolds_write_pstate]
  simpa [condOf, Cond.bits, Clif.Sem.intcc] using condOn_cmp_64 .eq x x

private theorem flags_ne (s : Arm.ArmState) (x : BitVec 64) : Arm.ConditionHolds 1#4 (flags s x) = false := by
  rw [flags, conditionHolds_write_pstate]
  simpa [condOf, Cond.bits, Clif.Sem.intcc] using condOn_cmp_64 .ne x x

private theorem cmp_exec {lo : Nat} (h : Small lo) (s : Arm.ArmState) (he : xreg lo s = xreg 0 s) :
    Arm.exec_inst (cmpI lo) s = flags (pcAdvance s s) (xreg 0 s) := by
  have hd : BitVec.ofNat 5 lo ≠ 31#5 := by apply rnum_ne (b := 31) <;> have := h.2 <;> omega
  have he' : Arm.r (.GPR (BitVec.ofNat 5 lo)) s = Arm.r (.GPR 0#5) s := he
  simp [cmpI, Arm.exec_inst, Arm.DPR.exec_add_sub_shifted_reg, Arm.write_gpr_zr, Arm.read_gpr_zr,
    Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.decode_shift, Arm.shift_reg, cmpFlags, flags,
    pcAdvance, hd, he', rnum, xreg]

private theorem ccmp_exec {hi : Nat} (h : Small hi) (s : Arm.ArmState) (he : xreg hi s = xreg 1 s)
    (hc : Arm.ConditionHolds 0#4 s = true) :
    Arm.exec_inst (ccmpI hi) s = pcAdvance s (flags s (xreg 1 s)) := by
  have hd : BitVec.ofNat 5 hi ≠ 31#5 := by apply rnum_ne (b := 31) <;> have := h.2 <;> omega
  have he' : Arm.r (.GPR (BitVec.ofNat 5 hi)) s = Arm.r (.GPR 1#5) s := he
  simp [ccmpI, Arm.exec_inst, Arm.DPR.exec_conditional_compare_reg, Arm.DPR.conditional_compare,
    Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc, cmpFlags, flags,
    pcAdvance, hc, hd, he', rnum, xreg, Arm.write_pstate, Arm.r_of_w_different]

private theorem cset_exec (s : Arm.ArmState) (hc : Arm.ConditionHolds 1#4 s = false) :
    Arm.exec_inst csetI s = Arm.w (.GPR 0#5) 1#64 (pcAdvance s s) := by
  simp [csetI, Arm.exec_inst, Arm.DPR.exec_conditional_select, Arm.read_gpr_zr,
    Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc, Arm.write_pc, pcAdvance, hc, Arm.BitVec.lsb]

private theorem one {env : Env} {i : Insn} {a : Arm.ArmInst} {s t : Arm.ArmState}
    (ha : i.toArmInst env = .ok a) (he : Arm.exec_inst a s = t)
    (hp : Arm.r .PC t = Arm.r .PC s + 4#64) (herr : Arm.r .ERR t = Arm.r .ERR s) :
    StepsOk env [.ins i] s t := by
  rw [← he] at hp herr ⊢
  exact steps_cons ha hp herr (Arm.ProgKeep.exec_inst_program _ _) rfl

/-- The actual subtract/conditional-subtract/CSET sequence sees the two reloaded halves. -/
theorem compare_steps (env : Env) {lo hi : Nat} (hl : Small lo) (hh : Small hi) (s : Arm.ArmState)
    (elo : xreg lo s = xreg 0 s) (ehi : xreg hi s = xreg 1 s) :
    ∃ t, StepsOk env (compareCode lo hi) s t ∧ xreg 0 t = 1#64 ∧ t.mem = s.mem ∧
      ∀ f, f ≠ .PC → f ≠ .GPR 0#5 → (∀ b, f ≠ .FLAG b) → Arm.r f t = Arm.r f s := by
  let s₁ := flags (pcAdvance s s) (xreg 0 s)
  have h₁ : StepsOk env [.ins (cmp lo)] s s₁ := by
    refine one (enc_cmp env hl) (cmp_exec hl s elo) ?_ ?_ <;>
      simp [s₁, pcAdvance, flags_keep, Arm.r_of_w_same, Arm.r_of_w_different]
  have hg (n : Nat) : xreg n s₁ = xreg n s := by
    simp [s₁, pcAdvance, xreg, flags_keep, Arm.r_of_w_different]
  let s₂ := pcAdvance s₁ (flags s₁ (xreg 1 s₁))
  let env₁ := {env with pc := env.pc + 4}
  have h₂ : StepsOk env₁ [.ins (ccmp hi)] s₁ s₂ := by
    refine one (enc_ccmp env₁ hh) (ccmp_exec hh s₁ (by rw [hg, hg, ehi]) (flags_eq ..)) ?_ ?_ <;>
      simp [s₂, pcAdvance, flags_keep, Arm.r_of_w_same, Arm.r_of_w_different]
  have hn : Arm.ConditionHolds 1#4 s₂ = false := by
    have h : Arm.ConditionHolds 1#4 s₂ = Arm.ConditionHolds 1#4 (flags s₁ (xreg 1 s₁)) := by
      simp [s₂, pcAdvance, Arm.ConditionHolds, Arm.read_flag, Arm.r_of_w_different] <;> rfl
    exact h.trans (flags_ne s₁ (xreg 1 s₁))
  let t := Arm.w (.GPR 0#5) 1#64 (pcAdvance s₂ s₂)
  let env₂ := {env with pc := env.pc + 8}
  have h₃ : StepsOk env₂ [.ins cset] s₂ t := by
    refine one rfl (cset_exec s₂ hn) ?_ ?_ <;>
      simp [t, pcAdvance, Arm.r_of_w_same, Arm.r_of_w_different]
  refine ⟨t, StepsOk.append (StepsOk.append h₁ h₂) h₃, Arm.r_of_w_same, ?_, ?_⟩
  · simp [t, s₂, s₁, pcAdvance, flags_mem, Arm.ArmState.mem_w_eq_mem]
  · intro f hp h0 hf
    simp [t, s₂, s₁, pcAdvance, flags_keep hf, Arm.r_of_w_different hp, Arm.r_of_w_different h0]

end E2E.I128Stack
