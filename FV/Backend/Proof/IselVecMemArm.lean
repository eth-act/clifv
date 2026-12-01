import FV.Backend.Proof.RegallocSlots
import FV.Backend.Proof.RegallocMem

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

/-- The normalized physical Q load uses the existing encoder and transfers 16 bytes. -/
theorem execMInst_qload_unsigned (ctx : FnCtx) (env : Env) {rd rn off : Nat}
    (hd : rd < 32) (hn : rn < 31) (hmod : off % 16 = 0) (hmax : off / 16 < 4096)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.unsignedOffset (.x rn) off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s + BitVec.ofNat 64 off) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unsigned_imm
    { size := 0#2, V := 1#1, opc := 3#2, imm12 := BitVec.ofNat 12 (off / 16),
      Rn := rnum rn, Rt := rnum rd })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.unsignedOffset (.x rn) off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      rnum, uField, LoadOp.bytes, hmod, hmax]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have hoff : (BitVec.ofNat 12 (off / 16)).toNat * 16 = off := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax]
    omega
  have he := exec_ldr_q_unsigned (rnum rn) (rnum rd) (BitVec.ofNat 12 (off / 16)) s hb
  rw [hoff] at he
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .unsignedOffset (.x rn) off) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The normalized physical Q store uses the same encoder with the full-width store opcode. -/
theorem execMInst_qstore_unsigned (ctx : FnCtx) (env : Env) {rd rn off : Nat}
    (hd : rd < 32) (hn : rn < 31) (hmod : off % 16 = 0) (hmax : off / 16 < 4096)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.unsignedOffset (.x rn) off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s + BitVec.ofNat 64 off)
          (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unsigned_imm
    { size := 0#2, V := 1#1, opc := 2#2, imm12 := BitVec.ofNat 12 (off / 16),
      Rn := rnum rn, Rt := rnum rd })
  have ht : (Insn.store .fpuStore128 (.v rd) (.unsignedOffset (.x rn) off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      rnum, uField, StoreOp.bytes, hmod, hmax]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have hoff : (BitVec.ofNat 12 (off / 16)).toNat * 16 = off := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax]
    omega
  have he := exec_str_q_unsigned (rnum rn) (rnum rd) (BitVec.ofNat 12 (off / 16)) s hb
  rw [hoff] at he
  have hl := lines_fpuStore128 (ctx := ctx) (m := .unsignedOffset (.x rn) off) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The physical encoder's unscaled Q load transfers 16 bytes at the signed displacement. -/
theorem execMInst_qload_unscaled (ctx : FnCtx) (env : Env) {rd rn : Nat} {off : Int}
    (hd : rd < 32) (hn : rn < 31) (hmin : -256 ≤ off) (hmax : off < 256)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.unscaled (.x rn) off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s + BitVec.ofInt 64 off) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unscaled_imm
    { size := 0#2, VR := 1#1, opc := 3#2, imm9 := BitVec.ofInt 9 off,
      Rn := rnum rn, Rt := rnum rd })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.unscaled (.x rn) off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      rnum, sField, hmin, hmax]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_ldur_q (rnum rn) (rnum rd) (BitVec.ofInt 9 off) s (fun h => (hb h).elim)
  rw [simm9_value off hmin hmax] at he
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .unscaled (.x rn) off) (pre := []) rfl (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The physical encoder's unscaled Q store writes 16 bytes at the signed displacement. -/
theorem execMInst_qstore_unscaled (ctx : FnCtx) (env : Env) {rd rn : Nat} {off : Int}
    (hd : rd < 32) (hn : rn < 31) (hmin : -256 ≤ off) (hmax : off < 256)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.unscaled (.x rn) off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s + BitVec.ofInt 64 off)
          (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unscaled_imm
    { size := 0#2, VR := 1#1, opc := 2#2, imm9 := BitVec.ofInt 9 off,
      Rn := rnum rn, Rt := rnum rd })
  have ht : (Insn.store .fpuStore128 (.v rd) (.unscaled (.x rn) off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      rnum, sField, hmin, hmax]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_stur_q (rnum rn) (rnum rd) (BitVec.ofInt 9 off) s (fun h => (hb h).elim)
  rw [simm9_value off hmin hmax] at he
  have hl := lines_fpuStore128 (ctx := ctx) (m := .unscaled (.x rn) off) (pre := []) rfl (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The physical scaled GPR-indexed Q load shifts the index by four and reads 16 bytes. -/
theorem execMInst_qload_scaled (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.regScaled (.x rn) (.x rm)) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) 3#3 1#1) 4 s) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 3#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := 3#3, S := 1#1 })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.regScaled (.x rn) (.x rm))).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_ldr_q_reg (rnum rn) (rnum rd) (rnum rm) 3#3 1#1 s
    (by decide) (fun h => (hb h).elim)
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .regScaled (.x rn) (.x rm)) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The physical scaled GPR-indexed Q store writes exactly 16 bytes at the scaled address. -/
theorem execMInst_qstore_scaled (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.regScaled (.x rn) (.x rm)) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) 3#3 1#1) 4 s) (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 2#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := 3#3, S := 1#1 })
  have ht : (Insn.store .fpuStore128 (.v rd) (.regScaled (.x rn) (.x rm))).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_str_q_reg (rnum rn) (rnum rd) (rnum rm) 3#3 1#1 s
    (by decide) (fun h => (hb h).elim)
  have hl := lines_fpuStore128 (ctx := ctx) (m := .regScaled (.x rn) (.x rm)) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- A physical Q load with an unscaled GPR index uses the byte displacement directly. -/
theorem execMInst_qload_reg (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.regReg (.x rn) (.x rm)) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) 3#3 0#1) 4 s) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 3#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := 3#3, S := 0#1 })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.regReg (.x rn) (.x rm))).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_ldr_q_reg (rnum rn) (rnum rd) (rnum rm) 3#3 0#1 s
    (by decide) (fun h => (hb h).elim)
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .regReg (.x rn) (.x rm)) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- A physical Q store with an unscaled GPR index writes 16 bytes at the byte displacement. -/
theorem execMInst_qstore_reg (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.regReg (.x rn) (.x rm)) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) 3#3 0#1) 4 s) (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 2#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := 3#3, S := 0#1 })
  have ht : (Insn.store .fpuStore128 (.v rd) (.regReg (.x rn) (.x rm))).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
      show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he := exec_str_q_reg (rnum rn) (rnum rd) (rnum rm) 3#3 0#1 s
    (by decide) (fun h => (hb h).elim)
  have hl := lines_fpuStore128 (ctx := ctx) (m := .regReg (.x rn) (.x rm)) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]

/-- The physical Q load encodes either signed or unsigned 32-bit index extension, with or
without element scaling. -/
theorem execMInst_qload_extended (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31) (e : ExtendOp)
    (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.load .fpuLoad128 (.v rd)
      (if scaled then .regScaledExtended (.x rn) (.x rm) e
       else .regExtended (.x rn) (.x rm) e) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) e.bits (if scaled then 1#1 else 0#1)) 4 s)
          s) s)) := by
  let m : AMode := if scaled then .regScaledExtended (.x rn) (.x rm) e
    else .regExtended (.x rn) (.x rm) e
  let sh : BitVec 1 := if scaled then 1 else 0
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 3#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := e.bits, S := sh })
  have ht : (Insn.load .fpuLoad128 (.v rd) m).toArmInst env = .ok a := by
    rcases he with rfl | rfl <;> cases scaled <;>
      simp [a, m, sh, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
        Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
        show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he' : Arm.BitVec.lsb e.bits 1 ≠ 0#1 := by
    rcases he with rfl | rfl <;> decide
  have hx := exec_ldr_q_reg (rnum rn) (rnum rd) (rnum rm) e.bits sh s he'
    (fun h => (hb h).elim)
  have hf : memFinalize ctx m 16 = .ok ([], m) := by cases scaled <;> rfl
  have hl := lines_fpuLoad128 hf (.v rd) fl {}
  change execMInst ctx env (.load .fpuLoad128 (.v rd) m fl) s = _
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [hx]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), hx]
  rfl

/-- The physical Q store encodes either signed or unsigned 32-bit index extension, with or
without element scaling. -/
theorem execMInst_qstore_extended (ctx : FnCtx) (env : Env) {rd rn rm : Nat}
    (hd : rd < 32) (hn : rn < 31) (hm : rm < 31) (e : ExtendOp)
    (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool)
    (fl : Clif.MemFlags) (s : Arm.ArmState) :
    execMInst ctx env (.store .fpuStore128 (.v rd)
      (if scaled then .regScaledExtended (.x rn) (.x rm) e
       else .regExtended (.x rn) (.x rm) e) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 (rnum rn) s +
          Arm.LDST.Reg_offset.value (.reg (rnum rm) e.bits (if scaled then 1#1 else 0#1)) 4 s)
          (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let m : AMode := if scaled then .regScaledExtended (.x rn) (.x rm) e
    else .regExtended (.x rn) (.x rm) e
  let sh : BitVec 1 := if scaled then 1 else 0
  let a := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 2#2, Rn := rnum rn, Rt := rnum rd,
      Rm := rnum rm, option := e.bits, S := sh })
  have ht : (Insn.store .fpuStore128 (.v rd) m).toArmInst env = .ok a := by
    rcases he with rfl | rfl <;> cases scaled <;>
      simp [a, m, sh, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
        Reg.encV, Reg.encSP, Reg.encZR, show rd ≤ 31 by omega, show rn ≤ 30 by omega,
        show rm ≤ 30 by omega, rnum]
  have hb : rnum rn ≠ 31#5 := by
    intro h
    have hh := congrArg BitVec.toNat h
    simp [rnum, Nat.mod_eq_of_lt (show rn < 32 by omega)] at hh
    omega
  have he' : Arm.BitVec.lsb e.bits 1 ≠ 0#1 := by
    rcases he with rfl | rfl <;> decide
  have hx := exec_str_q_reg (rnum rn) (rnum rd) (rnum rm) e.bits sh s he'
    (fun h => (hb h).elim)
  have hf : memFinalize ctx m 16 = .ok ([], m) := by cases scaled <;> rfl
  have hl := lines_fpuStore128 hf (.v rd) fl {}
  change execMInst ctx env (.store .fpuStore128 (.v rd) m fl) s = _
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [hx]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), hx]
  rfl

/-- At width 16, a frame base plus displacement normalizes to signed immediate, scaled
immediate, or an exact scratch-register displacement. -/
theorem qMemFinalize_regOffset (ctx : FnCtx) (base : Reg) (off : Int) :
    (∃ k : Int, k = off ∧ -256 ≤ k ∧ k < 256 ∧
      memFinalize ctx (.regOffset base off) 16 = .ok ([], .unscaled base k)) ∨
    (∃ k : Nat, (k : Int) = off ∧ k % 16 = 0 ∧ k / 16 < 4096 ∧
      memFinalize ctx (.regOffset base off) 16 = .ok ([], .unsignedOffset base k)) ∨
    memFinalize ctx (.regOffset base off) 16 =
      .ok (loadConst64 (.x 16) (u64 off), .regExtended base (.x 16) .sxtx) := by
  cases h9 : simm9? off with
  | some k =>
    have hk : k = off ∧ -256 ≤ k ∧ k ≤ 255 := by
      simp only [simm9?] at h9
      split at h9 <;> simp_all
    exact .inl ⟨k, hk.1, hk.2.1, by have := hk.2.2; omega, by simp [memFinalize, h9]⟩
  | none =>
    cases hu : uimm12Scaled? off 16 with
    | some k =>
      have hk : (k : Int) = off ∧ k % 16 = 0 ∧ k ≤ 4095 * 16 := by
        simp only [uimm12Scaled?] at hu
        split at hu
        · rename_i hc
          simp only [Option.some.injEq] at hu
          subst hu
          obtain ⟨h0, h1, h2⟩ := hc
          exact ⟨Int.toNat_of_nonneg h0, by simpa using h2, by omega⟩
        · cases hu
      exact .inr (.inl ⟨k, hk.1, hk.2.1, by have := hk.2.2; omega,
        by simp [memFinalize, h9, hu]⟩)
    | none => exact .inr (.inr (by simp [memFinalize, h9, hu]))

/-- Materializing a large frame offset in x16 preserves the base and computes the exact
signed byte displacement, including offsets that wrap modulo the address width. -/
theorem qFrameScratch_addr (ctx : FnCtx) (base : Reg) (off : Int) (s : Arm.ArmState)
    (hbase : base = .sp ∨ base = .x 29) (pc : BitVec 64) :
    (AMode.regExtended base (.x 16) .sxtx).addr ctx 16
      (pcx s 16 pc (BitVec.ofNat 64 (u64 off))) = regX s base + BitVec.ofInt 64 off := by
  have hB : regX (pcx s 16 pc (BitVec.ofNat 64 (u64 off))) base = regX s base := by
    rcases hbase with rfl | rfl <;>
      simp [pcx, regX, rnum, spOf, Arm.r_of_w_different]
  have h16 : regX (pcx s 16 pc (BitVec.ofNat 64 (u64 off))) (.x 16) =
      BitVec.ofNat 64 (u64 off) := by
    simp [pcx, regX, rnum, Arm.r_of_w_different, Arm.r_of_w_same]
  change regX (pcx s 16 pc (BitVec.ofNat 64 (u64 off))) base +
    Arm.extend_reg (regX (pcx s 16 pc (BitVec.ofNat 64 (u64 off))) (.x 16))
      (Arm.decode_reg_extend 7#3) 0 = _
  rw [hB, h16, sxtx_id, ofNat_u64]

/-- A scaled-immediate Q load from aligned SP has the same 16-byte transfer as a GPR base. -/
theorem exec_ldr_q_unsigned_sp (rt : BitVec 5) (off : BitVec 12) (s : Arm.ArmState)
    (halign : Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_unsigned_imm
      { size := 0#2, V := 1#1, opc := 3#2, imm12 := off, Rn := 31#5, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_sfp 128 rt (Arm.read_mem_bytes 16
          (Arm.read_gpr 64 31#5 s + BitVec.ofNat 64 (off.toNat * 16)) s) s) := by
  simp [Arm.exec_inst, Arm.LDST.exec_reg_imm_unsigned_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, Arm.LDST.Reg_offset.value, halign, Arm.BitVec.lsb,
    qOffset] <;> rfl

/-- A scaled-immediate Q store to aligned SP writes the full register payload. -/
theorem exec_str_q_unsigned_sp (rt : BitVec 5) (off : BitVec 12) (s : Arm.ArmState)
    (halign : Arm.CheckSPAlignment s) :
    Arm.exec_inst (.LDST (.Reg_unsigned_imm
      { size := 0#2, V := 1#1, opc := 2#2, imm12 := off, Rn := 31#5, Rt := rt })) s =
      Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (Arm.read_gpr 64 31#5 s + BitVec.ofNat 64 (off.toNat * 16))
          (Arm.read_sfp 128 rt s) s) := by
  simp [Arm.exec_inst, Arm.LDST.exec_reg_imm_unsigned_offset, Arm.LDST.exec_reg_imm_common,
    Arm.LDST.supported_simd_reg_imm, Arm.LDST.reg_imm_constrain_unpredictable,
    Arm.LDST.reg_imm_operation, Arm.LDST.Reg_offset.value, halign, Arm.BitVec.lsb,
    Arm.ldst_read, qOffset] <;> rfl

/-- Executing a scaled-immediate physical Q load from aligned SP reads the whole payload. -/
theorem execMInst_qload_unsigned_sp (ctx : FnCtx) (env : Env) {rd off : Nat}
    (hd : rd < 32) (hmod : off % 16 = 0) (hmax : off / 16 < 4096)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (halign : Arm.CheckSPAlignment s) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.unsignedOffset .sp off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (spOf s + BitVec.ofNat 64 off) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unsigned_imm
    { size := 0#2, V := 1#1, opc := 3#2, imm12 := BitVec.ofNat 12 (off / 16),
      Rn := 31#5, Rt := rnum rd })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.unsignedOffset .sp off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, rnum, uField, LoadOp.bytes, hmod, hmax]
  have hoff : (BitVec.ofNat 12 (off / 16)).toNat * 16 = off := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax]
    omega
  have he := exec_ldr_q_unsigned_sp (rnum rd) (BitVec.ofNat 12 (off / 16)) s halign
  rw [hoff] at he
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .unsignedOffset .sp off) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]
  rfl

/-- Executing a scaled-immediate physical Q store to aligned SP writes the whole payload. -/
theorem execMInst_qstore_unsigned_sp (ctx : FnCtx) (env : Env) {rd off : Nat}
    (hd : rd < 32) (hmod : off % 16 = 0) (hmax : off / 16 < 4096)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (halign : Arm.CheckSPAlignment s) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.unsignedOffset .sp off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (spOf s + BitVec.ofNat 64 off) (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unsigned_imm
    { size := 0#2, V := 1#1, opc := 2#2, imm12 := BitVec.ofNat 12 (off / 16),
      Rn := 31#5, Rt := rnum rd })
  have ht : (Insn.store .fpuStore128 (.v rd) (.unsignedOffset .sp off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega, rnum, uField, StoreOp.bytes, hmod, hmax]
  have hoff : (BitVec.ofNat 12 (off / 16)).toNat * 16 = off := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax]
    omega
  have he := exec_str_q_unsigned_sp (rnum rd) (BitVec.ofNat 12 (off / 16)) s halign
  rw [hoff] at he
  have hl := lines_fpuStore128 (ctx := ctx) (m := .unsignedOffset .sp off) (pre := []) rfl
    (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]
  rfl

/-- The physical encoder's unscaled Q load transfers 16 bytes at the signed displacement. -/
theorem execMInst_qload_unscaled_sp (ctx : FnCtx) (env : Env) {rd : Nat} {off : Int}
    (hd : rd < 32) (hmin : -256 ≤ off) (hmax : off < 256)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (halign : Arm.CheckSPAlignment s) :
    execMInst ctx env (.load .fpuLoad128 (.v rd) (.unscaled .sp off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (spOf s + BitVec.ofInt 64 off) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unscaled_imm
    { size := 0#2, VR := 1#1, opc := 3#2, imm9 := BitVec.ofInt 9 off,
      Rn := 31#5, Rt := rnum rd })
  have ht : (Insn.load .fpuLoad128 (.v rd) (.unscaled .sp off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega,
      rnum, sField, hmin, hmax]
  have he := exec_ldur_q (31#5) (rnum rd) (BitVec.ofInt 9 off) s (fun _ => halign)
  rw [simm9_value off hmin hmax] at he
  have hl := lines_fpuLoad128 (ctx := ctx) (m := .unscaled .sp off) (pre := []) rfl (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]
  rfl

/-- The physical encoder's unscaled Q store writes 16 bytes at the signed displacement. -/
theorem execMInst_qstore_unscaled_sp (ctx : FnCtx) (env : Env) {rd : Nat} {off : Int}
    (hd : rd < 32) (hmin : -256 ≤ off) (hmax : off < 256)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (halign : Arm.CheckSPAlignment s) :
    execMInst ctx env (.store .fpuStore128 (.v rd) (.unscaled .sp off) fl) s =
      some (Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (spOf s + BitVec.ofInt 64 off)
          (Arm.read_sfp 128 (rnum rd) s) s)) := by
  let a := Arm.ArmInst.LDST (.Reg_unscaled_imm
    { size := 0#2, VR := 1#1, opc := 2#2, imm9 := BitVec.ofInt 9 off,
      Rn := 31#5, Rt := rnum rd })
  have ht : (Insn.store .fpuStore128 (.v rd) (.unscaled .sp off)).toArmInst env = .ok a := by
    simp [a, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, Reg.encSP, show rd ≤ 31 by omega,
      rnum, sField, hmin, hmax]
  have he := exec_stur_q (31#5) (rnum rd) (BitVec.ofInt 9 off) s (fun _ => halign)
  rw [simm9_value off hmin hmax] at he
  have hl := lines_fpuStore128 (ctx := ctx) (m := .unscaled .sp off) (pre := []) rfl (.v rd) fl {}
  simp only [execMInst, hl, List.nil_append]
  rw [execLines_one ht (by rw [he]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same]), he]
  rfl

/-- The emitted large-offset Q load line uses the entire scratch register as a byte index. -/
theorem qload_frameScratch_line (env : Env) (b : Reg) (hb : b = .sp ∨ b = .x 29) {rd : Nat}
    (hd : rd < 32) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s) :
    ∃ ai, (Insn.load .fpuLoad128 (.v rd) (.regExtended b (.x 16) .sxtx)).toArmInst env = .ok ai ∧
      Arm.exec_inst ai s = Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_sfp 128 (rnum rd) (Arm.read_mem_bytes 16
          (regX s b + regX s (.x 16)) s) s) := by
  have hb' : BaseOk b := by rcases hb with rfl | rfl <;> simp [BaseOk]
  obtain ⟨rn, hrn, hbase, _⟩ := enc_base hb' s
  let ai := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 3#2, Rn := rn, Rt := rnum rd,
      Rm := 16#5, option := 7#3, S := 0#1 })
  refine ⟨ai, ?_, ?_⟩
  · simp [ai, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, LoadOp.fields, ldstFields,
      Reg.encV, hrn, Reg.encZR, show rd ≤ 31 by omega, ExtendOp.bits, rnum]
  · change Arm.exec_inst (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 3#2, Rn := rn, Rt := rnum rd,
        Rm := 16#5, option := 7#3, S := 0#1 })) s = _
    rw [exec_ldr_q_reg _ _ _ _ _ _ (by decide) (fun _ => ha)]
    rw [hbase]
    simp [Arm.LDST.Reg_offset.value, sxtx_id, Arm.read_gpr_zr, Arm.read_gpr, regX, rnum]

/-- The emitted large-offset Q store line uses the entire scratch register as a byte index. -/
theorem qstore_frameScratch_line (env : Env) (b : Reg) (hb : b = .sp ∨ b = .x 29) {rd : Nat}
    (hd : rd < 32) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s) :
    ∃ ai, (Insn.store .fpuStore128 (.v rd) (.regExtended b (.x 16) .sxtx)).toArmInst env = .ok ai ∧
      Arm.exec_inst ai s = Arm.write_pc (Arm.read_pc s + 4#64)
        (Arm.write_mem_bytes 16 (regX s b + regX s (.x 16)) (Arm.read_sfp 128 (rnum rd) s) s) := by
  have hb' : BaseOk b := by rcases hb with rfl | rfl <;> simp [BaseOk]
  obtain ⟨rn, hrn, hbase, _⟩ := enc_base hb' s
  let ai := Arm.ArmInst.LDST (.Reg_reg_offset
    { size := 0#2, V := 1#1, opc := 2#2, Rn := rn, Rt := rnum rd,
      Rm := 16#5, option := 7#3, S := 0#1 })
  refine ⟨ai, ?_, ?_⟩
  · simp [ai, Insn.toArmInst, Insn.armFields, Arm.ArmInst.norm, StoreOp.fields, ldstFields,
      Reg.encV, hrn, Reg.encZR, show rd ≤ 31 by omega, ExtendOp.bits, rnum]
  · change Arm.exec_inst (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 2#2, Rn := rn, Rt := rnum rd,
        Rm := 16#5, option := 7#3, S := 0#1 })) s = _
    rw [exec_str_q_reg _ _ _ _ _ _ (by decide) (fun _ => ha)]
    rw [hbase]
    simp [Arm.LDST.Reg_offset.value, sxtx_id, Arm.read_gpr_zr, Arm.read_gpr, regX, rnum]

/-- The scratch setup followed by the Q load reads the original frame address, not an
address derived from the old scratch-register contents. -/
theorem qload_frameScratch_steps (ctx : FnCtx) (env : Env) (b : Reg) (hb : b = .sp ∨ b = .x 29)
    (off : Int) {rd : Nat} (hd : rd < 32) (fl : Clif.MemFlags) (s : Arm.ArmState)
    (ha : Arm.CheckSPAlignment s) :
    let pre := loadConst64 (.x 16) (u64 off)
    let t := pcx s 16 (Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length))
      (BitVec.ofNat 64 (u64 off))
    StepsOk env (pre ++ [.ins (.load .fpuLoad128 (.v rd) (.regExtended b (.x 16) .sxtx))
      fl.trapCode]) s
      (Arm.write_pc (Arm.read_pc t + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (regX s b + BitVec.ofInt 64 off) s) t)) := by
  dsimp only
  let pre := loadConst64 (.x 16) (u64 off)
  let pc := Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length)
  let t := pcx s 16 pc (BitVec.ofNat 64 (u64 off))
  have ht : Arm.CheckSPAlignment t := by
    simpa [t, pcx, Arm.CheckSPAlignment, Arm.read_gpr, Arm.r_of_w_different] using ha
  have haddr : regX t b + regX t (.x 16) = regX s b + BitVec.ofInt 64 off := by
    have h := qFrameScratch_addr ctx b off s hb pc
    change regX t b + Arm.extend_reg (regX t (.x 16)) (Arm.decode_reg_extend 7#3) 0 = _ at h
    simpa only [sxtx_id] using h
  have hread (a : BitVec 64) : Arm.read_mem_bytes 16 a t = Arm.read_mem_bytes 16 a s :=
    read_mem_bytes_congr _ _ (fun _ _ => by simp [t, pcx, Arm.ArmState.mem_w_eq_mem])
  obtain ⟨ai, henc, hex⟩ := qload_frameScratch_line
    { env with pc := env.pc + 4 * pre.length } b hb hd t ht
  refine StepsOk.append (steps_loadConst64 env (n := 16) (by omega) (u64 off) s)
    ⟨ai, henc, ?_, ?_, ?_, ?_⟩
  · rw [hex]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same] <;> rfl
  · rw [hex]; simp [Arm.write_pc, Arm.write_sfp, Arm.r_of_w_different] <;> rfl
  · rw [hex]; simp [Arm.write_pc, Arm.write_sfp, Arm.w_program] <;> rfl
  · change _ = Arm.exec_inst ai t
    rw [hex, haddr, hread]

/-- The scratch setup followed by the Q store writes the original frame address, using the original Q payload. -/
theorem qstore_frameScratch_steps (ctx : FnCtx) (env : Env) (b : Reg) (hb : b = .sp ∨ b = .x 29)
    (off : Int) {rd : Nat} (hd : rd < 32) (fl : Clif.MemFlags) (s : Arm.ArmState)
    (ha : Arm.CheckSPAlignment s) :
    let pre := loadConst64 (.x 16) (u64 off)
    let t := pcx s 16 (Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length))
      (BitVec.ofNat 64 (u64 off))
    StepsOk env (pre ++ [.ins (.store .fpuStore128 (.v rd) (.regExtended b (.x 16) .sxtx))
      fl.trapCode]) s
      (Arm.write_pc (Arm.read_pc t + 4#64) (Arm.write_mem_bytes 16 (regX s b + BitVec.ofInt 64 off)
        (Arm.read_sfp 128 (rnum rd) s) t)) := by
  dsimp only
  let pre := loadConst64 (.x 16) (u64 off)
  let pc := Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length)
  let t := pcx s 16 pc (BitVec.ofNat 64 (u64 off))
  have ht : Arm.CheckSPAlignment t := by
    simpa [t, pcx, Arm.CheckSPAlignment, Arm.read_gpr, Arm.r_of_w_different] using ha
  have haddr : regX t b + regX t (.x 16) = regX s b + BitVec.ofInt 64 off := by
    have h := qFrameScratch_addr ctx b off s hb pc
    change regX t b + Arm.extend_reg (regX t (.x 16)) (Arm.decode_reg_extend 7#3) 0 = _ at h
    simpa only [sxtx_id] using h
  have hvalue : Arm.read_sfp 128 (rnum rd) t = Arm.read_sfp 128 (rnum rd) s := by
    simp [t, pcx, Arm.read_sfp, Arm.r_of_w_different]
  obtain ⟨ai, henc, hex⟩ := qstore_frameScratch_line
    { env with pc := env.pc + 4 * pre.length } b hb hd t ht
  refine StepsOk.append (steps_loadConst64 env (n := 16) (by omega) (u64 off) s)
    ⟨ai, henc, ?_, ?_, ?_, ?_⟩
  · rw [hex]; simp [Arm.read_pc, Arm.write_pc, Arm.r_of_w_same] <;> rfl
  · rw [hex]; simp [Arm.write_pc, Arm.r_of_write_mem_bytes, Arm.r_of_w_different] <;> rfl
  · rw [hex]; simp [Arm.write_pc, Arm.write_mem_bytes_program, Arm.w_program] <;> rfl
  · change _ = Arm.exec_inst ai t
    rw [hex, haddr, hvalue]

/-- The emitted scratch-form Q load reads the original frame address and preserves its trap tag. -/
theorem execMInst_qload_frameScratch (ctx : FnCtx) (env : Env) (b : Reg)
    (hb : b = .sp ∨ b = .x 29) (m : AMode) (off : Int) {rd : Nat} (hd : rd < 32)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s)
    (hf : memFinalize ctx m 16 =
      .ok (loadConst64 (.x 16) (u64 off), .regExtended b (.x 16) .sxtx)) :
    let pre := loadConst64 (.x 16) (u64 off)
    let t := pcx s 16 (Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length))
      (BitVec.ofNat 64 (u64 off))
    execMInst ctx env (.load .fpuLoad128 (.v rd) m fl) s =
      some (Arm.write_pc (Arm.read_pc t + 4#64) (Arm.write_sfp 128 (rnum rd)
        (Arm.read_mem_bytes 16 (regX s b + BitVec.ofInt 64 off) s) t)) := by
  dsimp only
  rw [execMInst, lines_fpuLoad128 hf]
  exact (qload_frameScratch_steps ctx env b hb off hd fl s ha).exec

/-- The emitted scratch-form Q store writes the original Q payload at the original frame address. -/
theorem execMInst_qstore_frameScratch (ctx : FnCtx) (env : Env) (b : Reg)
    (hb : b = .sp ∨ b = .x 29) (m : AMode) (off : Int) {rd : Nat} (hd : rd < 32)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s)
    (hf : memFinalize ctx m 16 =
      .ok (loadConst64 (.x 16) (u64 off), .regExtended b (.x 16) .sxtx)) :
    let pre := loadConst64 (.x 16) (u64 off)
    let t := pcx s 16 (Arm.r .PC s + BitVec.ofNat 64 (4 * pre.length))
      (BitVec.ofNat 64 (u64 off))
    execMInst ctx env (.store .fpuStore128 (.v rd) m fl) s =
      some (Arm.write_pc (Arm.read_pc t + 4#64) (Arm.write_mem_bytes 16
        (regX s b + BitVec.ofInt 64 off) (Arm.read_sfp 128 (rnum rd) s) t)) := by
  dsimp only
  rw [execMInst, lines_fpuStore128 hf]
  exact (qstore_frameScratch_steps ctx env b hb off hd fl s ha).exec

/-- A frame-relative Q load uses the address computed by the original pseudo addressing mode. -/
theorem execMInst_qload_frame (ctx : FnCtx) (env : Env) (b : Reg)
    (hb : b = .sp ∨ b = .x 29) (m : AMode) (off : Int) {rd : Nat} (hd : rd < 32)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s)
    (hf : memFinalize ctx m 16 = memFinalize ctx (.regOffset b off) 16) :
    ∃ (pc : BitVec 64) (o : Option (BitVec 64)),
      execMInst ctx env (.load .fpuLoad128 (.v rd) m fl) s =
        some (Arm.w .PC pc (Arm.write_sfp 128 (rnum rd)
          (Arm.read_mem_bytes 16 (regX s b + BitVec.ofInt 64 off) s) (x16w o s))) := by
  rcases qMemFinalize_regOffset ctx b off with ⟨k, rfl, hlo, hhi, hk⟩ |
      ⟨k, heq, hm, hq, hk⟩ | hk
  · have hrun : execMInst ctx env (.load .fpuLoad128 (.v rd) m fl) s =
        execMInst ctx env (.load .fpuLoad128 (.v rd) (.unscaled b k) fl) s := by
      simp only [execMInst, lines_fpuLoad128 (hf.trans hk), lines_fpuLoad128
        (show memFinalize ctx (.unscaled b k) 16 = .ok ([], .unscaled b k) from rfl)]
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [hrun]
    rcases hb with rfl | rfl
    · exact execMInst_qload_unscaled_sp ctx env hd hlo hhi fl s ha
    · exact execMInst_qload_unscaled ctx env hd (by decide : 29 < 31) hlo hhi fl s
  · have hrun : execMInst ctx env (.load .fpuLoad128 (.v rd) m fl) s =
        execMInst ctx env (.load .fpuLoad128 (.v rd) (.unsignedOffset b k) fl) s := by
      simp only [execMInst, lines_fpuLoad128 (hf.trans hk), lines_fpuLoad128
        (show memFinalize ctx (.unsignedOffset b k) 16 = .ok ([], .unsignedOffset b k) from rfl)]
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [hrun, ← heq]
    rcases hb with rfl | rfl
    · exact execMInst_qload_unsigned_sp ctx env hd hm hq fl s ha
    · exact execMInst_qload_unsigned ctx env hd (by decide : 29 < 31) hm hq fl s
  · let c := BitVec.ofNat 64 (u64 off)
    let pc := Arm.r .PC s + BitVec.ofNat 64 (4 * (loadConst64 (.x 16) (u64 off)).length)
    let t := pcx s 16 pc c
    refine ⟨Arm.read_pc t + 4#64, some c, ?_⟩
    rw [execMInst_qload_frameScratch ctx env b hb m off hd fl s ha (hf.trans hk)]
    change some (Arm.w .PC _ (Arm.write_sfp 128 _ _ (Arm.w .PC pc (Arm.w (.GPR 16#5) c s)))) = _
    simp only [Arm.write_sfp, x16w]
    rw [Arm.w_of_w_commute (fld1 := .SFP _) (fld2 := .PC) (by simp), Arm.w_of_w_shadow]

/-- A frame-relative Q store uses the address computed by the original pseudo addressing mode. -/
theorem execMInst_qstore_frame (ctx : FnCtx) (env : Env) (b : Reg)
    (hb : b = .sp ∨ b = .x 29) (m : AMode) (off : Int) {rd : Nat} (hd : rd < 32)
    (fl : Clif.MemFlags) (s : Arm.ArmState) (ha : Arm.CheckSPAlignment s)
    (hf : memFinalize ctx m 16 = memFinalize ctx (.regOffset b off) 16) :
    ∃ (pc : BitVec 64) (o : Option (BitVec 64)),
      execMInst ctx env (.store .fpuStore128 (.v rd) m fl) s =
        some (Arm.w .PC pc (Arm.write_mem_bytes 16 (regX s b + BitVec.ofInt 64 off)
          (Arm.read_sfp 128 (rnum rd) s) (x16w o s))) := by
  rcases qMemFinalize_regOffset ctx b off with ⟨k, rfl, hlo, hhi, hk⟩ |
      ⟨k, heq, hm, hq, hk⟩ | hk
  · have hrun : execMInst ctx env (.store .fpuStore128 (.v rd) m fl) s =
        execMInst ctx env (.store .fpuStore128 (.v rd) (.unscaled b k) fl) s := by
      simp only [execMInst, lines_fpuStore128 (hf.trans hk), lines_fpuStore128
        (show memFinalize ctx (.unscaled b k) 16 = .ok ([], .unscaled b k) from rfl)]
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [hrun]
    rcases hb with rfl | rfl
    · exact execMInst_qstore_unscaled_sp ctx env hd hlo hhi fl s ha
    · exact execMInst_qstore_unscaled ctx env hd (by decide : 29 < 31) hlo hhi fl s
  · have hrun : execMInst ctx env (.store .fpuStore128 (.v rd) m fl) s =
        execMInst ctx env (.store .fpuStore128 (.v rd) (.unsignedOffset b k) fl) s := by
      simp only [execMInst, lines_fpuStore128 (hf.trans hk), lines_fpuStore128
        (show memFinalize ctx (.unsignedOffset b k) 16 = .ok ([], .unsignedOffset b k) from rfl)]
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [hrun, ← heq]
    rcases hb with rfl | rfl
    · exact execMInst_qstore_unsigned_sp ctx env hd hm hq fl s ha
    · exact execMInst_qstore_unsigned ctx env hd (by decide : 29 < 31) hm hq fl s
  · let c := BitVec.ofNat 64 (u64 off)
    let pc := Arm.r .PC s + BitVec.ofNat 64 (4 * (loadConst64 (.x 16) (u64 off)).length)
    let t := pcx s 16 pc c
    refine ⟨Arm.read_pc t + 4#64, some c, ?_⟩
    rw [execMInst_qstore_frameScratch ctx env b hb m off hd fl s ha (hf.trans hk)]
    change some (Arm.w .PC _ (Arm.write_mem_bytes 16 _ _ (Arm.w .PC pc (Arm.w (.GPR 16#5) c s)))) = _
    rw [write_mem_bytes_w (f := .PC), Arm.w_of_w_shadow]
    rfl

end Backend.Proof
