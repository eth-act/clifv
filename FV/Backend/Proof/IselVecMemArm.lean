import FV.Backend.Proof.RegallocSlots

namespace Backend.Proof

open Isle.Aarch64

/-- The selected native Q load retains the address and the source's flags. -/
theorem ofV_fpuLoad128 {m : V} {am : AMode} (h : m.amode? = some am)
    (rd : Reg) (fl : Clif.MemFlags) :
    MInst.ofV (.data tyMInst VIdx.MInst.FpuLoad128 [.reg rd, m, .op (.memFlags fl)]) =
      some (.load .fpuLoad128 rd am fl) := by
  change (m.amode?.bind fun a => some (MInst.load .fpuLoad128 rd a fl)) = _
  rw [h]
  rfl

/-- The selected native Q store retains the address and the source's flags. -/
theorem ofV_fpuStore128 {m : V} {am : AMode} (h : m.amode? = some am)
    (rd : Reg) (fl : Clif.MemFlags) :
    MInst.ofV (.data tyMInst VIdx.MInst.FpuStore128 [.reg rd, m, .op (.memFlags fl)]) =
      some (.store .fpuStore128 rd am fl) := by
  change (m.amode?.bind fun a => some (MInst.store .fpuStore128 rd a fl)) = _
  rw [h]
  rfl

private theorem qOffset (off : BitVec 12) :
    off.setWidth 64 <<< 4 = BitVec.ofNat 64 (off.toNat * 16) := by
  apply BitVec.eq_of_toNat_eq
  have h : off.toNat < 2 ^ 64 := by have := off.isLt; omega
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

/-- A native Q load through an ordinary GPR transfers all 16 bytes, with no writeback. -/
theorem exec_ldr_q_unsigned (rn rt : BitVec 5) (off : BitVec 12) (s : Arm.ArmState)
    (hbase : rn ≠ 31#5) :
    Arm.exec_inst (.LDST (.Reg_unsigned_imm
      { size := 0#2, V := 1#1, opc := 3#2, imm12 := off, Rn := rn, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_sfp 128 rt
          (Arm.read_mem_bytes 16 (Arm.read_gpr 64 rn s + BitVec.ofNat 64 (off.toNat * 16)) s) s) := by
  simp [Arm.exec_inst, Arm.LDST.exec_reg_imm_unsigned_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, Arm.LDST.Reg_offset.value, hbase, Arm.BitVec.lsb,
    qOffset]
  rfl

/-- A native Q store through an ordinary GPR writes all 16 bytes, with no writeback. -/
theorem exec_str_q_unsigned (rn rt : BitVec 5) (off : BitVec 12) (s : Arm.ArmState)
    (hbase : rn ≠ 31#5) :
    Arm.exec_inst (.LDST (.Reg_unsigned_imm
      { size := 0#2, V := 1#1, opc := 2#2, imm12 := off, Rn := rn, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 rn s + BitVec.ofNat 64 (off.toNat * 16))
          (Arm.read_sfp 128 rt s) s) := by
  simp [Arm.exec_inst, Arm.LDST.exec_reg_imm_unsigned_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, Arm.LDST.Reg_offset.value, hbase, Arm.BitVec.lsb,
    Arm.ldst_read, qOffset]
  rfl

/-- The signed unscaled Q load reads exactly 16 bytes; an SP base must be aligned. -/
theorem exec_ldur_q (rn rt : BitVec 5) (off : BitVec 9) (s : Arm.ArmState)
    (hbase : rn = 31#5 → Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_unscaled_imm
      { size := 0#2, VR := 1#1, opc := 3#2, imm9 := off, Rn := rn, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_sfp 128 rt (Arm.read_mem_bytes 16 (Arm.read_gpr 64 rn s + off.signExtend 64) s) s) := by
  have ha : ¬ (rn = 31#5 ∧ ¬ Arm.CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (hbase hr)
  simp only [Arm.exec_inst, Arm.LDST.exec_reg_unscaled_imm, Arm.LDST.exec_ldstur,
    show (BitVec.extractLsb' 1 1 3#2 ++ 0#2).toNat = 4 by decide,
    show (3#2).getLsbD 0 = true by decide, show ¬ (4 > 4) by decide,
    ha, ite_true, ite_false, reduceCtorEq]
  simp only [Arm.write_sfp, Arm.read_pc,
    Arm.r_of_w_different (show Arm.StateField.PC ≠ .SFP rt by intro hc; cases hc)]
  rfl

/-- The signed unscaled Q store writes exactly 16 bytes; an SP base must be aligned. -/
theorem exec_stur_q (rn rt : BitVec 5) (off : BitVec 9) (s : Arm.ArmState)
    (hbase : rn = 31#5 → Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_unscaled_imm
      { size := 0#2, VR := 1#1, opc := 2#2, imm9 := off, Rn := rn, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 rn s + off.signExtend 64) (Arm.read_sfp 128 rt s) s) := by
  have ha : ¬ (rn = 31#5 ∧ ¬ Arm.CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (hbase hr)
  simp only [Arm.exec_inst, Arm.LDST.exec_reg_unscaled_imm, Arm.LDST.exec_ldstur,
    show (BitVec.extractLsb' 1 1 2#2 ++ 0#2).toNat = 4 by decide,
    show (2#2).getLsbD 0 = false by decide, show ¬ (4 > 4) by decide,
    ha, ite_true, ite_false, Bool.false_eq_true]
  simp only [Arm.read_pc, Arm.r_of_write_mem_bytes]
  rfl

/-- The Q load uses the encoded extend and optional shift by four. -/
theorem exec_ldr_q_reg (rn rt rm : BitVec 5) (ext : BitVec 3) (scaled : BitVec 1)
    (s : Arm.ArmState) (he : Arm.BitVec.lsb ext 1 ≠ 0#1)
    (hbase : rn = 31#5 → Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 3#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_sfp 128 rt (Arm.read_mem_bytes 16
          (Arm.read_gpr 64 rn s + Arm.LDST.Reg_offset.value (.reg rm ext scaled) 4 s) s) s) := by
  have ha : ¬ (rn = 31#5 ∧ ¬ Arm.CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (hbase hr)
  simp [Arm.exec_inst, Arm.LDST.exec_reg_reg_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, he, ha, show Arm.BitVec.lsb (3#2) 0 = 1#1 by decide,
    show (Arm.BitVec.lsb (3#2) 1 ++ 0#2).toNat = 4 by decide] <;> rfl

/-- The Q store uses the same encoded address calculation as the Q load. -/
theorem exec_str_q_reg (rn rt rm : BitVec 5) (ext : BitVec 3) (scaled : BitVec 1)
    (s : Arm.ArmState) (he : Arm.BitVec.lsb ext 1 ≠ 0#1)
    (hbase : rn = 31#5 → Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 2#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16
          (Arm.read_gpr 64 rn s + Arm.LDST.Reg_offset.value (.reg rm ext scaled) 4 s)
          (Arm.read_sfp 128 rt s) s) := by
  have ha : ¬ (rn = 31#5 ∧ ¬ Arm.CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (hbase hr)
  simp [Arm.exec_inst, Arm.LDST.exec_reg_reg_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, Arm.ldst_read, he, ha,
    show Arm.BitVec.lsb (2#2) 0 = 0#1 by decide,
    show (Arm.BitVec.lsb (2#2) 1 ++ 0#2).toNat = 4 by decide] <;> rfl

/-- Address setup precedes the 16-byte load; only the load carries the source trap tag. -/
theorem lines_fpuLoad128 {ctx : FnCtx} {m am : AMode} {pre : List Line}
    (h : memFinalize ctx m 16 = .ok (pre, am)) (rd : Reg) (fl : Clif.MemFlags) (ps : PState) :
    MInst.lines ctx (.load .fpuLoad128 rd m fl) ps =
      .ok (pre ++ [.ins (.load .fpuLoad128 rd am) fl.trapCode], ps) := by
  change (do
    let (pre', am') ← memFinalize ctx m 16
    pure (pre' ++ [Line.ins (.load .fpuLoad128 rd am') fl.trapCode], ps)) = _
  rw [h]
  rfl

/-- The store likewise emits its original trap tag after address setup. -/
theorem lines_fpuStore128 {ctx : FnCtx} {m am : AMode} {pre : List Line}
    (h : memFinalize ctx m 16 = .ok (pre, am)) (rd : Reg) (fl : Clif.MemFlags) (ps : PState) :
    MInst.lines ctx (.store .fpuStore128 rd m fl) ps =
      .ok (pre ++ [.ins (.store .fpuStore128 rd am) fl.trapCode], ps) := by
  change (do
    let (pre', am') ← memFinalize ctx m 16
    pure (pre' ++ [Line.ins (.store .fpuStore128 rd am') fl.trapCode], ps)) = _
  rw [h]
  rfl

end Backend.Proof
