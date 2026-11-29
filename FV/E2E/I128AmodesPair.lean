import FV.E2E.I128StackPair
import FV.E2E.MemTrapStatement

namespace E2E.I128Amodes

open Backend Backend.Proof I128Stack

/-- The 7-bit signed immediate of a 64-bit register-pair operation, in bytes. -/
structure Disp where
  bytes : Int
  bounds : -512 ≤ bytes ∧ bytes < 512
  scaled : bytes % 8 = 0

def Disp.bits (d : Disp) : BitVec 64 := BitVec.ofInt 64 d.bytes

def Disp.check (v : Int) : Option Disp :=
  if h : (-512 ≤ v ∧ v < 512) ∧ v % 8 = 0 then some ⟨v, h.1, h.2⟩ else none

private theorem disp_decode (d : Disp) :
    (BitVec.ofInt 7 (d.bytes / 8)).signExtend 64 <<< (3 : Nat) = d.bits := by
  obtain ⟨lo, hi⟩ := d.bounds
  have h : (BitVec.ofInt 7 (d.bytes / 8)).signExtend 64 = BitVec.ofInt 64 (d.bytes / 8) := by
    rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by decide : 7 ≤ 64)]
    simp only [BitVec.toInt_ofInt]
    rw [Int.bmod_eq_of_le (m := 2^7) (by omega) (by omega),
      Int.bmod_eq_of_le (m := 2^64) (by omega) (by omega)]
  have sh (x : BitVec 64) : x <<< (3 : Nat) = x * 8#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, Nat.mul_comm]
  rw [h, sh]
  change BitVec.ofInt 64 (d.bytes / 8) * BitVec.ofInt 64 8 = _
  rw [← BitVec.ofInt_mul]
  have := d.scaled
  congr 1
  omega

def pairInsn (load : Bool) (r : Nat) (off : Disp) : Insn :=
  (if load then Insn.ldp else Insn.stp) (.x 0) (.x 1) (.unscaled (.x r) off.bytes)

def pairOp (load : Bool) (r : Nat) (off : Disp) : Arm.ArmInst :=
  .LDST (.Reg_pair_signed_offset {
    opc := 2, V := 0, L := b1 load, imm7 := BitVec.ofInt 7 (off.bytes / 8),
    Rt := 0, Rt2 := 1, Rn := rnum r })

theorem pair_enc (l : Bool) (env : Env) {r : Nat} (hr : Small r) (off : Disp) :
    (pairInsn l r off).toArmInst env = .ok (pairOp l r off) := by
  have hR : r ≤ 30 := by have := hr.2; omega
  have hOff : (-64 : Int) ≤ off.bytes / 8 ∧ off.bytes / 8 < 64 := by
    have := off.bounds; omega
  cases l <;> simp (config := {decide := true}) [pairInsn, pairOp, Insn.toArmInst, Insn.armFields,
    Reg.encZR, Reg.encSP, hR, off.scaled, sField, hOff, b1, rnum,
    bind, Except.bind, pure, Except.pure] <;> rfl

def pairAddr (s : Arm.ArmState) (r : Nat) (off : Disp) : BitVec 64 := xreg r s + off.bits

private theorem notZr {r : Nat} (hr : Small r) : rnum r ≠ 31#5 := by
  apply rnum_ne (b := 31) (by have := hr.2; omega) (by decide)
  have := hr.2; omega

theorem exec_load {r : Nat} (hr : Small r) (off : Disp) (s : Arm.ArmState) :
    Arm.exec_inst (pairOp true r off) s = Arm.w .PC (Arm.r .PC s + 4#64)
      (readPair s (pairAddr s r off) 0 1) := by
  simp (config := {decide := true}) [pairOp, Arm.exec_inst, Arm.LDST.exec_reg_pair_signed_offset,
    Arm.LDST.exec_reg_pair_common, Arm.LDST.reg_pair_operation, Arm.LDST.reg_pair_constrain_unpredictable,
    readPair, pairAddr, Arm.write_pc, Arm.read_pc, Arm.read_gpr, Arm.ldst_write, Arm.write_gpr_zr,
    Arm.write_gpr, notZr hr, disp_decode off, Arm.BitVec.lsb, b1, xreg] <;> rfl

theorem exec_store {r : Nat} (hr : Small r) (off : Disp) (s : Arm.ArmState) :
    Arm.exec_inst (pairOp false r off) s = Arm.w .PC (Arm.r .PC s + 4#64)
      (writePair s (pairAddr s r off) 0 1) := by
  let i : Arm.LDST.Reg_pair_cls :=
    { opc := 2, SIMD? := false, L? := false, wback := false, postindex := false,
      imm7 := BitVec.ofInt 7 (off.bytes / 8), Rt2 := 1, Rn := rnum r, Rt := 0 }
  obtain ⟨str, hs⟩ : ∃ str, Arm.exec_inst (pairOp false r off) s =
      Arm.LDST.exec_reg_pair_common i str s := ⟨_, rfl⟩
  have hnormal : Arm.LDST.exec_reg_pair_common i str s =
      Arm.w .PC (Arm.r .PC s + 4#64) (Arm.LDST.reg_pair_operation i str false 64 off.bits s (by decide)) := by
    simp [Arm.LDST.exec_reg_pair_common, Arm.LDST.reg_pair_constrain_unpredictable,
      i, Arm.BitVec.lsb, disp_decode off, Arm.write_pc, Arm.read_pc]
  rw [hs, hnormal]
  have hn : BitVec.ofNat 5 r ≠ 31#5 := notZr hr
  simp (config := {decide := true}) [Arm.LDST.reg_pair_operation, i, Arm.read_gpr, Arm.ldst_read, Arm.read_gpr_zr,
    hn, writePair, pairAddr, xreg, BitVec.cast_eq, rnum]

open Concurrency Concurrency.ArmInstFoot

/-- One combined 16-byte read is observable before transferring either half. -/
theorem load_footprint {r : Nat} (hr : Small r) (off : Disp) (s : Arm.ArmState) :
    instEvs (pairOp true r off) s =
      [⟨.plainR, pairAddr s r off, 16, ArmFoot.readM 16 (pairAddr s r off) s.mem⟩] := by
  simp (config := {decide := true}) [instEvs, pairOp, pairEvs, Arm.LDST.reg_pair_constrain_unpredictable,
    notZr hr, Arm.read_gpr, pairAddr, b1, Arm.BitVec.lsb, disp_decode off, xreg] <;> exact ⟨rfl, rfl⟩

theorem load_fault {r : Nat} (hr : Small r) (off : Disp) (s : Arm.ArmState) {mp : ArmFault.MemMap}
    (bad : ∃ k < 16, (mp (pairAddr s r off + BitVec.ofNat 64 k)).allows .R = false) :
    ArmFault.InstFaults mp (pairOp true r off) s := by
  obtain ⟨k, hk, hb⟩ := bad
  refine ArmFault.instFaults_of_byte (e := ⟨.plainR, pairAddr s r off, 16,
    ArmFoot.readM 16 (pairAddr s r off) s.mem⟩) ?_ hk hb
  rw [load_footprint hr off s]
  exact List.mem_cons_self

end E2E.I128Amodes
