import FV.E2E.Statement
import FV.Backend.Proof.NativeQABI

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- Stack probes below a non-wrapping frame cannot touch incoming arguments. -/
theorem probeHit_above_entry {af : AFunc} {sp a : BitVec 64}
    (hroom : 16 + 4096 * probeCount (probeTotal af.frameSize af.isCaller) ≤ sp.toNat)
    (ha : sp.toNat ≤ a.toNat) : probeHit af sp a = false := by
  suffices hh : probeHitN (probeCount (probeTotal af.frameSize af.isCaller)) sp a = false by
    simp [probeHit, hh]
  unfold probeHitN probeHitB
  apply List.any_eq_false.mpr
  intro k hk h
  have hk' := List.mem_range.mp hk
  have hsp := sp.isLt
  have h16 : (16#64 : BitVec 64) ≤ sp := by change 16 ≤ sp.toNat; omega
  have hs16 := BitVec.toNat_sub_of_le h16
  change (sp - 16#64).toNat = sp.toNat - 16 at hs16
  have hoff : (BitVec.ofNat 64 (4096 * (k + 1))).toNat = 4096 * (k + 1) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hle : BitVec.ofNat 64 (4096 * (k + 1)) ≤ sp - 16#64 := by
    change (BitVec.ofNat 64 (4096 * (k + 1))).toNat ≤ (sp - 16#64).toNat
    rw [hoff, hs16]
    omega
  have hp := BitVec.toNat_sub_of_le hle
  rw [hs16, hoff] at hp
  have hle' : sp - 16#64 - BitVec.ofNat 64 (4096 * (k + 1)) ≤ a := by
    change (sp - 16#64 - BitVec.ofNat 64 (4096 * (k + 1))).toNat ≤ a.toNat
    omega
  have hd := BitVec.toNat_sub_of_le hle'
  rw [hp] at hd
  have hlt := of_decide_eq_true h
  omega

/-- A Q stack argument's bytes are unchanged at actual register-level body entry,
including functions that use inline stack probes. -/
theorem qStackArg_bodyBytes {af : AFunc} {entry body : Arm.ArmState}
    (h : BodyEntry af entry body)
    (hroom : 16 + 4096 * probeCount (probeTotal af.frameSize af.isCaller) ≤ (spv entry).toNat)
    {off : Nat} (hfit : (spv entry).toNat + off + 16 ≤ 2 ^ 64) :
    Arm.read_mem_bytes 16 (spv entry + BitVec.ofNat 64 off) body =
      Arm.read_mem_bytes 16 (spv entry + BitVec.ofNat 64 off) entry := by
  apply read_mem_bytes_congr
  intro k hk
  rw [h.mem]
  apply probeMem_of_not
  apply probeHit_above_entry hroom
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hok : (BitVec.ofNat 64 (off + k)).toNat = off + k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by rw [hok]; omega), hok]
  omega

/-- The callee's actual frame-relative load reads the complete incoming Q payload. -/
theorem qStackArg_load_entry {af : AFunc} {entry body : Arm.ArmState}
    (h : BodyEntry af entry body) (hframe : af.frame = true)
    (hroom : 16 + 4096 * probeCount (probeTotal af.frameSize af.isCaller) ≤ (spv entry).toNat)
    (halign : Arm.CheckSPAlignment body) (ctx : FnCtx) (env : Env)
    {v : Clif.Val} {off d : Nat} (hd : d < 32) (hb : v.ty.bytes = 16)
    (harg : StackArgAt v off entry) :
    ∃ loaded, execMInst ctx env (.load .fpuLoad128 (.v d) (.fpOffset (16 + (off : Int))) trustedFlags)
      body = some loaded ∧ VHolds v (regVal loaded (.v d)) := by
  have hfp : regX body (.x 29) = spv entry - 16 := by
    simpa [regX, xreg, rnum, hframe] using h.fp
  have haddr : regX body (.x 29) + BitVec.ofInt 64 (16 + (off : Int)) =
      spv entry + BitVec.ofNat 64 off := by
    rw [BitVec.ofInt_add]
    exact qStackAddr_eq _ _ off hfp
  obtain ⟨pc, tmp, hload⟩ := execMInst_qload_frame ctx env (.x 29) (.inr rfl)
    (.fpOffset (16 + (off : Int))) (16 + (off : Int)) hd trustedFlags body halign rfl
  have hfit := harg.fits
  rw [hb] at hfit
  rw [haddr, qStackArg_bodyBytes h hroom hfit] at hload
  refine ⟨_, hload, ?_⟩
  simp only [VHolds, regVal, Arm.write_sfp, Arm.r_of_w_different (by simp : .SFP (rnum d) ≠ .PC),
    Arm.r_of_w_same, BitVec.setWidth_eq]
  have hbytes := harg.bytes
  rw [hb] at hbytes
  exact hbytes

end E2E
