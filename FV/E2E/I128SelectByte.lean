import FV.E2E.I128CondConsumers

namespace E2E.I128Cond
open Backend Backend.Proof E2E.I128Cmp

private def sxtByte : Insn := .bfm .sBfm false (.x 7) (.x 0) 0 7
private def subsByte : Insn := .aluRRRExtend .subS false .xzr (.x 7) (.x 9) .sxtb

def signedByteCode (k : Nat) : List Line := [.ins (movWZ 9 k), .ins sxtByte, .ins subsByte]

private def sx (v : BitVec 64) : BitVec 32 := (v.setWidth 8).signExtend 32

private theorem sxt_steps (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins sxtByte] s (put 7 ((sx (xreg 0 s)).setWidth 64) s) := by
  let cls := Arm.Bitfield_cls.mk 0#1 0#2 0b100110#6 0#1 0#6 7#6 0#5 7#5
  let a : Arm.ArmInst := .DPI (.Bitfield cls)
  apply ins_put (a := a) rfl
  change Arm.DPI.exec_bitfield cls s = _
  have hb := exec_bfm32 0#2 (.inl rfl) 0 7 (by decide) (by decide) 0#5 7#5 s
  unfold cls
  rw [hb, ite_eq_left rfl, bfm_sxt]
  simp [Arm.write_pc, Arm.read_pc, Arm.write_gpr_zr, Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr,
    Arm.r_of_w_different, put, nextPC, rn, sx, xreg, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
  change Arm.w .PC _ (Arm.w (.GPR 7#5) _ s) = Arm.w (.GPR 7#5) _ (Arm.w .PC _ s)
  rw [Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 7#5)]

private theorem subs_steps (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins subsByte] s (withFlags s (cmpFlags ((xreg 7 s).setWidth 32) (sx (xreg 9 s)))) := by
  let a : Arm.ArmInst := .DPR (.Add_sub_ext_reg
    { sf := 0#1, op := 1#1, S := 1#1, opt := 0#2, Rm := 9#5,
      option := 4#3, imm3 := 0#3, Rn := 7#5, Rd := 31#5 })
  apply ins_flags (a := a) rfl
  have he : Arm.extend_reg ((xreg 9 s).setWidth 32) (Arm.decode_reg_extend 4#3) 0 = sx (xreg 9 s) := by
    show ((BitVec.extractLsb' 0 8 ((xreg 9 s).setWidth 32)).signExtend 32) <<< 0 = _
    rw [BitVec.shiftLeft_zero, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 32)]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 32)]
    rfl
  simp only [a, Arm.exec_inst, Arm.DPR.exec_add_sub_ext_reg, BitVec.reduceToNat, BitVec.reduceEq, Nat.reduceGT,
    false_or, ite_false, ite_true, Nat.shiftLeft_zero, not_true_eq_false, and_false]
  have hr : Arm.read_gpr_zr 32 9#5 s = (xreg 9 s).setWidth 32 := by rfl
  rw [hr, he]
  rfl

theorem signedByte_steps (e : Env) (s : Arm.ArmState) (cc : Clif.IntCC) (k : Nat)
    (hk : k < 4096) (hs : signedCC cc = true) :
    ∃ t, StepsOk e (signedByteCode k) s t ∧ Keeps s t ∧
      (∀ q : Gpr, 2 ≤ q.val → q.val ≤ 5 → xreg q.val t = xreg q.val s) ∧
      Arm.ConditionHolds (condOf cc).bits t = Clif.Sem.intcc cc ((xreg 0 s).setWidth 8) (BitVec.ofNat 8 k) := by
  let lit := BitVec.ofNat 64 k
  let u := put 9 lit s
  let z := (sx (xreg 0 s)).setWidth 64
  let v := put 7 z u
  let p := cmpFlags (sx (xreg 0 s)) (sx lit)
  have hu0 : xreg 0 u = xreg 0 s := put_other (q := 0) (by decide) lit s
  have h1 := movWZ_steps e s 9 k (by omega)
  have h2 := sxt_steps {e with pc := e.pc+4} u
  rw [hu0] at h2
  have h3 := subs_steps {e with pc := e.pc+8} v
  have h7 : xreg 7 v = z := put_same 7 z u
  have h9 : xreg 9 v = lit := (put_other (q := 9) (by decide) z u).trans (put_same 9 lit s)
  rw [h7, h9, show z.setWidth 32 = sx (xreg 0 s) from
    (BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)).trans (BitVec.setWidth_eq _)] at h3
  refine ⟨withFlags v p, StepsOk.append (StepsOk.append h1 h2) h3,
    ((put_keeps 9 lit s).trans (put_keeps 7 z u)).trans (keeps_flags v p), ?_, ?_⟩
  · intro q hq hq'
    have hq7 : rn q ≠ rn 7 := by
      intro he
      have h := congrArg BitVec.toNat he
      have hlt : q.val < 32 := by omega
      simp only [rn, BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt hlt] at h
      omega
    have hq9 : rn q ≠ rn 9 := by
      intro he
      have h := congrArg BitVec.toNat he
      have hlt : q.val < 32 := by omega
      simp only [rn, BitVec.toNat_ofNat, Nat.reducePow, Nat.mod_eq_of_lt hlt] at h
      omega
    rw [flags_reg, put_other hq7, put_other hq9]
  · unfold withFlags
    rw [conditionHolds_write_pstate]
    have h := condOn_cmp_32 cc (sx (xreg 0 s)) (sx lit)
    rw [h]
    unfold sx lit
    rw [BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64)]
    exact intcc_signExtend_8 cc hs _ _

theorem signedByte_lines (k : Nat) : ∀ ln ∈ signedByteCode k, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  simp only [signedByteCode, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_, _, rfl, rfl⟩

end E2E.I128Cond
