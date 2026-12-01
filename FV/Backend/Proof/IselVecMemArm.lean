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

end Backend.Proof
