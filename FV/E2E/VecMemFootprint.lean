import FV.E2E.ExecWrites
import FV.ArmFault.Step

namespace E2E.ExecBytes

open Arm E2E.ExecFrame

/-- The indexed Q load's binary footprint is one contiguous 16-byte read. -/
theorem memReads_ldr_q_reg (rn rt rm : BitVec 5) (ext : BitVec 3) (scaled : BitVec 1)
    (s : ArmState) :
    MemReads (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 3#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s =
      [(read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s, 16)] := by
  simp only [MemReads, RegImm.reads, RegImm.ofRegOffset, RegImm.addr, RegImm.memop,
    RegImm.scale, show Arm.BitVec.lsb (3#2) 0 = 1#1 by decide,
    show (Arm.BitVec.lsb (3#2) 1 ++ 0#2).toNat = 4 by decide]
  rfl

/-- The indexed Q store's binary footprint is one contiguous 16-byte write. -/
theorem memWrites_str_q_reg (rn rt rm : BitVec 5) (ext : BitVec 3) (scaled : BitVec 1)
    (s : ArmState) :
    MemWrites (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 2#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s =
      [(read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s, 16)] := by
  simp only [MemWrites, RegImm.writes, RegImm.ofRegOffset, RegImm.addr, RegImm.memop,
    RegImm.scale, show Arm.BitVec.lsb (2#2) 0 = 0#1 by decide,
    show (Arm.BitVec.lsb (2#2) 1 ++ 0#2).toNat = 4 by decide]
  rfl

open Concurrency Concurrency.ArmInstFoot

/-- A forbidden byte anywhere in an indexed Q load's 16-byte range faults before the transfer. -/
theorem execF_ldr_q_reg_fault (mp : ArmFault.MemMap) (rn rt rm : BitVec 5) (ext : BitVec 3)
    (scaled : BitVec 1) (s : ArmState) (he : Arm.BitVec.lsb ext 1 ≠ 0#1)
    (ha : rn = 31#5 → CheckSPAlignment s) {k : Nat} (hk : k < 16)
    (hdeny : (mp (read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s +
      BitVec.ofNat 64 k)).allows .R = false) :
    ArmFault.execF mp (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 3#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s = write_err ArmFault.memFault s := by
  apply ArmFault.execF_fault
  have halign : ¬ (rn = 31#5 ∧ ¬ CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (ha hr)
  simp only [ArmFault.InstFaults, instEvs, he, ite_false]
  have hr : ArmFault.evsOk mp
      (immEvs ⟨0#2, 3#2, rn, rt, true, false, false, .reg rm ext scaled⟩ s) =
      ((List.range 16).all fun i =>
        (mp (read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s +
          BitVec.ofNat 64 i)).allows .R) := by
    simp [immEvs, halign, ArmFault.evsOk, ArmFault.evOk, LDST.supported_simd_reg_imm,
      LDST.reg_imm_constrain_unpredictable, Arm.BitVec.lsb]
    rfl
  change ArmFault.evsOk mp (immEvs ⟨0#2, 3#2, rn, rt, true, false, false, .reg rm ext scaled⟩ s) =
    false
  rw [hr]
  rw [Bool.eq_false_iff]
  intro h
  have h' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hdeny] at h'
  cases h'

/-- A denied write byte anywhere in a valid indexed Q store's range faults in the Arm model. -/
theorem execF_str_q_reg_fault (mp : ArmFault.MemMap) (rn rt rm : BitVec 5) (ext : BitVec 3)
    (scaled : BitVec 1) (s : ArmState) (he : Arm.BitVec.lsb ext 1 ≠ 0#1)
    (ha : rn = 31#5 → CheckSPAlignment s) {k : Nat} (hk : k < 16)
    (hdeny : (mp (read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s +
      BitVec.ofNat 64 k)).allows .W = false) :
    ArmFault.execF mp (.LDST (.Reg_reg_offset
      { size := 0#2, V := 1#1, opc := 2#2, Rn := rn, Rt := rt, Rm := rm,
        option := ext, S := scaled })) s = write_err ArmFault.memFault s := by
  apply ArmFault.execF_fault
  have halign : ¬ (rn = 31#5 ∧ ¬ CheckSPAlignment s) := fun ⟨hr, hn⟩ => hn (ha hr)
  simp only [ArmFault.InstFaults, instEvs, he, ite_false]
  have hr : ArmFault.evsOk mp
      (immEvs ⟨0#2, 2#2, rn, rt, true, false, false, .reg rm ext scaled⟩ s) =
      ((List.range 16).all fun i =>
        (mp (read_gpr 64 rn s + LDST.Reg_offset.value (.reg rm ext scaled) 4 s +
          BitVec.ofNat 64 i)).allows .W) := by
    simp [immEvs, halign, ArmFault.evsOk, ArmFault.evOk, LDST.supported_simd_reg_imm,
      LDST.reg_imm_constrain_unpredictable, Arm.BitVec.lsb]
    rfl
  change ArmFault.evsOk mp (immEvs ⟨0#2, 2#2, rn, rt, true, false, false, .reg rm ext scaled⟩ s) =
    false
  rw [hr, Bool.eq_false_iff]
  intro h
  have h' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  rw [hdeny] at h'
  cases h'

end E2E.ExecBytes
