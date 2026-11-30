import FV.E2E.ProbeOffMachine
import FV.Opt.Proof.MidValMem
import FV.Clif.MemTrap

/-!
# Native 16-byte pair operations used by stack leaves

Signed-offset LDP/STP neither write back the base nor split the memory access into two
independent potentially wrapping CLIF operations. The register written by the second half
may equal the base; the address is read from the pre-instruction state. Equal load
destinations and accesses through register 31 are never admitted by this checker.
-/

namespace E2E.I128Stack
open Backend Backend.Proof

abbrev word (s : Arm.ArmState) : BitVec 128 := xreg 1 s ++ xreg 0 s

def addrInsn (r off : Nat) : Insn :=
  if off = 0 then .mov true (.x r) .sp else .aluImm12 .add true (.x r) .sp ⟨off, false⟩

def pairMode (r off : Nat) : AMode := .unscaled (.x r) off

def Small (n : Nat) : Prop := 2 ≤ n ∧ n < 19
instance (n : Nat) : Decidable (Small n) := inferInstanceAs (Decidable (_ ∧ _))

def PairOff (n : Nat) : Prop := n < 512 ∧ n % 8 = 0
instance (n : Nat) : Decidable (PairOff n) := inferInstanceAs (Decidable (_ ∧ _))

/-- The encoded pointer computation has no arithmetic other than a small offset from SP. -/
theorem exec_addr (env : Env) {r off : Nat} (hr : Small r) (ho : off < 4096) (u : Arm.ArmState) :
    execLines env [.ins (addrInsn r off)] u = some
      (Arm.w (.GPR (rnum r)) (spOf u + BitVec.ofNat 64 off) (Arm.w .PC (Arm.r .PC u + 4#64) u)) := by
  by_cases hz : off = 0
  · subst off
    simpa [addrInsn, rnum, spOf] using exec_mov_sp env (d := r) (by have := hr.2; omega) u
  · simpa [addrInsn, hz, rnum, spOf] using exec_add_sp env (d := r) (by have := hr.2; omega) ho u

theorem eq_register {n m : Nat} (hn : n < 32) (hm : m < 32) (hne : n ≠ m) :
    Arm.StateField.GPR (rnum n) ≠ .GPR (rnum m) :=
  fun h => rnum_ne hn hm hne (Arm.StateField.GPR.inj h)

private theorem off_dec {off : Nat} (h : PairOff off) :
    ((BitVec.ofNat 7 (off / 8)).signExtend 64 <<< 3) = BitVec.ofNat 64 off := by
  obtain ⟨hl, hm⟩ := h
  have hn : off / 8 < 64 := by omega
  have hs : (BitVec.ofNat 7 (off / 8)).msb = false := by
    simp [BitVec.msb_eq_decide, Nat.mod_eq_of_lt (show off / 8 < 128 by omega), hn]
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hs]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show off / 8 < 128 by omega)]
  omega

private def pairOp (load : Bool) (r lo hi off : Nat) : Arm.ArmInst :=
  .LDST (.Reg_pair_signed_offset {
    opc := 2, V := 0, L := b1 load, imm7 := BitVec.ofNat 7 (off / 8)
    Rt := rnum lo, Rt2 := rnum hi, Rn := rnum r })

private theorem pair_enc (l : Bool) (env : Env) {r lo hi off : Nat} (hr : r < 31) (hl : lo < 31)
    (hh : hi < 31) (hd : lo ≠ hi) (hoff : PairOff off) :
    Insn.toArmInst env ((if l then Insn.ldp else Insn.stp) (.x lo) (.x hi) (pairMode r off)) =
      .ok (pairOp l r lo hi off) := by
  have hLo : lo ≤ 30 := by omega
  have hHi : hi ≤ 30 := by omega
  have hR : r ≤ 30 := by omega
  have hnd : BitVec.ofNat 5 lo ≠ BitVec.ofNat 5 hi := rnum_ne (by omega) (by omega) hd
  have hm : (off : Int) % 8 = 0 := by exact_mod_cast hoff.2
  have hdiv : (off : Int) / 8 = ((off / 8 : Nat) : Int) := by omega
  have hU : (off / 8 : Nat) < 64 := by have := hoff.1; omega
  have hb : -(2 ^ (7 - 1) : Int) ≤ ((off / 8 : Nat) : Int) ∧
      ((off / 8 : Nat) : Int) < 2 ^ (7 - 1) := by omega
  cases l <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Insn.toArmInst, Insn.armFields, Reg.encZR,
      Reg.encSP, pairMode, pairOp, Arm.ArmInst.norm, hLo, hHi, hR, hnd, hm, sField, b1, rnum,
      bind, Except.bind, pure, Except.pure] <;>
    simp only [hdiv, hb, ite_true, BitVec.ofInt_natCast] <;> rfl

def pairAddr (s : Arm.ArmState) (r off : Nat) : BitVec 64 := xreg r s + BitVec.ofNat 64 off

def writePair (s : Arm.ArmState) (a : BitVec 64) (lo hi : Nat) : Arm.ArmState :=
  Arm.write_mem_bytes 16 a (xreg hi s ++ xreg lo s) s

def readPair (s : Arm.ArmState) (a : BitVec 64) (lo hi : Nat) : Arm.ArmState :=
  let v := Arm.read_mem_bytes 16 a s
  Arm.w (.GPR (rnum hi)) (v.extractLsb' 64 64) (Arm.w (.GPR (rnum lo)) (v.extractLsb' 0 64) s)

private theorem exec_pair_load {r lo hi off : Nat} (hr : r < 31) (hl : lo < 31) (hh : hi < 31)
    (hd : lo ≠ hi) (ho : PairOff off) (u : Arm.ArmState) :
    Arm.exec_inst (pairOp true r lo hi off) u = Arm.w .PC (Arm.r .PC u + 4#64)
      (readPair u (pairAddr u r off) lo hi) := by
  have hnd : BitVec.ofNat 5 lo ≠ BitVec.ofNat 5 hi := rnum_ne (by omega) (by omega) hd
  have hndl : BitVec.ofNat 5 lo ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  have hndh : BitVec.ofNat 5 hi ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  have hndr : BitVec.ofNat 5 r ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  simp [pairOp, Arm.exec_inst, Arm.LDST.exec_reg_pair_signed_offset, Arm.LDST.exec_reg_pair_common,
    Arm.LDST.reg_pair_operation, Arm.LDST.reg_pair_constrain_unpredictable, readPair, pairAddr,
    Arm.write_pc, Arm.read_pc, Arm.read_gpr, Arm.ldst_write, Arm.write_gpr_zr, Arm.write_gpr,
    hnd, hndl, hndh, hndr, off_dec ho, Arm.BitVec.lsb, b1, xreg, rnum]

private theorem exec_pair_store {r lo hi off : Nat} (hr : r < 31) (hl : lo < 31) (hh : hi < 31)
    (ho : PairOff off) (u : Arm.ArmState) :
    Arm.exec_inst (pairOp false r lo hi off) u = Arm.w .PC (Arm.r .PC u + 4#64)
      (writePair u (pairAddr u r off) lo hi) := by
  have hndl : BitVec.ofNat 5 lo ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  have hndh : BitVec.ofNat 5 hi ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  have hndr : BitVec.ofNat 5 r ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
  let i : Arm.LDST.Reg_pair_cls := {
    opc := 2, SIMD? := false, L? := false, wback := false, postindex := false
    imm7 := BitVec.ofNat 7 (off / 8), Rt2 := rnum hi, Rn := rnum r, Rt := rnum lo }
  obtain ⟨str, hs⟩ : ∃ str, Arm.exec_inst (pairOp false r lo hi off) u =
      Arm.LDST.exec_reg_pair_common i str u := ⟨_, rfl⟩
  have hnormal : Arm.LDST.exec_reg_pair_common i str u =
      Arm.w .PC (Arm.r .PC u + 4#64)
        (Arm.LDST.reg_pair_operation i str false 64 (BitVec.ofNat 64 off) u (by decide)) := by
    simp [Arm.LDST.exec_reg_pair_common, Arm.LDST.reg_pair_constrain_unpredictable,
      i, Arm.BitVec.lsb, off_dec ho, Arm.write_pc, Arm.read_pc]
  rw [hs, hnormal]
  simp [Arm.LDST.reg_pair_operation, i, Arm.read_gpr, Arm.ldst_read, Arm.read_gpr_zr,
    hndl, hndh, hndr, writePair, pairAddr, xreg, rnum, BitVec.cast_eq]

private theorem step_of_single {env : Env} {u v : Arm.ArmState} {i : Insn} {t : Option Clif.TrapCode}
    (h : execLines env [.ins i t] u = some v)
    (hpc : Arm.r .PC v = Arm.r .PC u + 4#64) (herr : Arm.r .ERR v = Arm.r .ERR u) :
    StepsOk env [.ins i t] u v := by
  simp only [execLines] at h
  split at h
  · rename_i a ha
    split at h
    · rename_i hp
      cases Option.some.inj h
      exact steps_cons ha hp herr (Arm.ProgKeep.exec_inst_program _ _) rfl
    · cases h
  · cases h

theorem steps_addr (env : Env) {r off : Nat} (hr : Small r) (ho : off < 4096) (u : Arm.ArmState) :
    StepsOk env [.ins (addrInsn r off)] u
      (Arm.w (.GPR (rnum r)) (spOf u + BitVec.ofNat 64 off) (Arm.w .PC (Arm.r .PC u + 4#64) u)) := by
  apply step_of_single (exec_addr env hr ho u)
  · simp [Arm.r_of_w_different, Arm.r_of_w_same]
  · simp [Arm.r_of_w_different]

theorem steps_load (env : Env) {r lo hi off : Nat} (hr : r < 31) (hl : lo < 31) (hh : hi < 31)
    (hd : lo ≠ hi) (ho : PairOff off) (t : Option Clif.TrapCode) (u : Arm.ArmState) :
    StepsOk env [.ins (.ldp (.x lo) (.x hi) (pairMode r off)) t] u
      (Arm.w .PC (Arm.r .PC u + 4#64) (readPair u (pairAddr u r off) lo hi)) := by
  have he := exec_pair_load hr hl hh hd ho u
  rw [← he]
  apply steps_cons (pair_enc true env hr hl hh hd ho)
  · simp [he, Arm.r_of_w_same]
  · simp [he, readPair, Arm.r_of_w_different]
  · exact Arm.ProgKeep.exec_inst_program ..
  · rfl

theorem steps_store (env : Env) {r off : Nat} (hr : r < 31) (ho : PairOff off)
    (t : Option Clif.TrapCode) (u : Arm.ArmState) :
    StepsOk env [.ins (.stp (.x 0) (.x 1) (pairMode r off)) t] u
      (Arm.w .PC (Arm.r .PC u + 4#64) (writePair u (pairAddr u r off) 0 1)) := by
  have he := exec_pair_store hr (lo := 0) (hi := 1) (by decide) (by decide) ho u
  rw [← he]
  apply steps_cons (pair_enc false env hr (by decide) (by decide) (by decide) ho)
  · simp [he, Arm.r_of_w_same]
  · simp [he, writePair, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]
  · exact Arm.ProgKeep.exec_inst_program ..
  · rfl

end E2E.I128Stack
