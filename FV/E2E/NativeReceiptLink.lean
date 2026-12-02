import FV.E2E.NativeReceiptArtifact
import FV.E2E.LinkArm

namespace E2E

open Backend Backend.Proof

/-- Reuse the linked machine's entry projection for a native receipt. The
supplied binary is the function slice from the caller's image. -/
def NativeReceiptArtifact.linkArt {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) (base : BitVec 64) (actual : FnBin) : Art :=
  ⟨k, r.body.vcode, r.vc, rf, r.af, r.asm, actual, base⟩

private theorem read_mem_bytes_enterAt (a : Art) (s : Arm.ArmState) (n : Nat) (addr : BitVec 64) :
    Arm.read_mem_bytes n addr (enterAt a s) = Arm.read_mem_bytes n addr s := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih => simp only [Arm.read_mem_bytes, Arm.read_mem, mem_enterAt, ih]

/-- Project a linked caller to the checked function's local program without
changing its incoming GPR, SIMD or stack values. The caller's memory must
contain the supplied words; merely installing a program in the model is
not evidence that its bytes occur in the image. -/
theorem NativeReceiptArtifact.linked_entry {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base : BitVec 64} {actual : FnBin}
    (hmatch : NativeBinaryMatch actual r.bin) {caller : Arm.ArmState} {args : List Clif.Val}
    (hargs : NativeQArgsIn f.sig args caller)
    (hwords : ∀ i w, actual.words[i]? = some w →
      Arm.read_mem_bytes 4 (base + BitVec.ofNat 64 (4 * i)) caller = w)
    (hfit : base.toNat + 4 * actual.words.size ≤ 2 ^ 64)
    (herr : Arm.r .ERR caller = .None) (halign : (spv caller).toNat % 16 = 0)
    (hstackCode : ∀ off v, (.stack off, v) ∈ r.locs.zip args → ∀ i < v.ty.bytes,
      ¬ CodeAddr (enterAt (r.linkArt base actual) caller) (spv caller + BitVec.ofNat 64 (off + i))) :
    let s := enterAt (r.linkArt base actual) caller
    AbiCall actual base (Arm.r .PC caller + 4) s ∧
      AbiCall r.bin base (Arm.r .PC caller + 4) s ∧ NativeQArgsIn f.sig args s := by
  let a := r.linkArt base actual
  have he : AbiCall actual base (Arm.r .PC caller + 4) (enterAt a caller) := by
    refine ⟨program_enterAt a caller, ?_, pc_enterAt a caller, ?_, x30_enterAt a caller,
      ?_, hfit⟩
    · intro i w hi
      simpa only [read_mem_bytes_enterAt] using hwords i w hi
    · rwa [r_enterAt a caller (by decide) (by decide)]
    · rwa [spv_enterAt]
  refine ⟨he, hmatch.abiCall he, ?_⟩
  obtain ⟨locs, area, hl, hty, hlen, ha⟩ := hargs
  have hloc := (nativeEntryStaticB_sound r.entryOk).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hl.symm.trans hloc))
  obtain ⟨_, ls, bs, _, hl', _, _, _, _, hp⟩ :=
    nativeQStackLayoutB_sound (nativeQStackLayoutB_complete hl)
  rw [hl] at hl'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj hl')
  refine ⟨r.locs, r.area, hl, hty, hlen, fun loc v hm => ?_⟩
  cases loc with
  | reg reg =>
    have hreg : reg.isArgReg = true := by
      have hpin := List.all_eq_true.mp hp _ (List.of_mem_zip hm).1
      cases reg <;> simp [nativeQArgLocB, Reg.isArgReg] at hpin ⊢ <;> omega
    change VHolds v (regVal (enterAt a caller) reg)
    rw [regVal_enterAt a caller hreg]
    exact ha _ _ hm
  | stack off =>
    have hv := ha (.stack off) v hm
    refine ⟨by simpa only [spv_enterAt] using hv.fits, ?_, ?_⟩
    · intro i hi
      rw [spv_enterAt]
      exact hstackCode off v hm i hi
    · simpa only [spv_enterAt, read_mem_bytes_enterAt] using hv.bytes

/-- For an out-of-code return address, the return established by the native
machine theorem is the one selected by `linkedCall`. Replay equality lets
the checked layout justify first return even for an external binary slice. -/
theorem NativeReceiptArtifact.linked_return {f : Clif.Function} {k : Nat} {rf : RFunc}
    (r : NativeReceiptArtifact f k rf) {base : BitVec 64} {actual : FnBin}
    (hmatch : NativeBinaryMatch actual r.bin) {caller : Arm.ArmState}
    {X : ExtSem} {H : ArmHooks} {n : Nat}
    (hra : ∀ i < actual.words.size,
      Arm.r .PC caller + 4 ≠ base + BitVec.ofNat 64 (4 * i))
    (hret : RetOf (r.linkArt base actual) caller
      (runX (ArmStepX X H r.asm) n (enterAt (r.linkArt base actual) caller))) :
    let a := r.linkArt base actual
    linkedCall (ArmStepX X H r.asm) a caller =
      Arm.set_program (runX (ArmStepX X H r.asm) n (enterAt a caller)) caller.program := by
  let a := r.linkArt base actual
  obtain ⟨lm, hlm⟩ := FnAsm.layout_labelOffsets r.encoded
  refine linkedCall_first hret fun i hi hri => ?_
  have hprog : (runX (ArmStepX X H r.asm) i (enterAt a caller)).program = r.bin.program base := by
    have hp := hri.2.2.1
    change _ = actual.program base at hp
    simpa only [FnBin.program, hmatch.words] using hp
  have hpc : ∀ j < r.bin.words.size,
      Arm.r .PC (runX (ArmStepX X H r.asm) i (enterAt a caller)) ≠
        base + BitVec.ofNat 64 (4 * j) := by
    intro j hj
    rw [hri.1]
    exact hra j (by simpa only [hmatch.words] using hj)
  have hn := retStuck (a := r.linkArt base r.bin) (X := X) (H := H) r.encoded hlm hprog hpc
    (n - i - 1)
  change Arm.r .ERR (runX (ArmStepX X H r.asm) (n - i - 1 + 1)
    (runX (ArmStepX X H r.asm) i (enterAt a caller))) ≠ .None at hn
  rw [← runX_add, show i + (n - i - 1 + 1) = n by omega] at hn
  exact hn hret.2.1

end E2E
