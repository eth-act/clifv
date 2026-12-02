import FV.Backend.Isel
import FV.Backend.Proof.IselVecMemArm
import FV.Arm.Memory.MemoryProofs

namespace Backend.Proof

set_option autoImplicit false

/-- Normal 128-bit vectors use the floating-point argument sequence at Q width. -/
theorem nativeQArgBytes_vec (sh : Clif.VShape) (hw : sh.width = 128) :
    nativeQArgBytes { ty := .vec sh, purpose := .normal } = .ok 16 ∧
      tyClass (.vec sh) = .float := by
  cases sh <;> first | exact ⟨rfl, rfl⟩ | cases hw

/-- An available SIMD argument register costs no outgoing stack space. -/
theorem argLocStep_q_reg (locs : Array ArgLoc) (nx nv off : Nat) (h : nv < 8) :
    argLocStep (locs, nx, nv, off) (.float, 16) =
      (locs.push (.reg (.v nv)), nx, nv + 1, off) := by
  simp [argLocStep, h]

/-- A stack-passed vector has a non-overlapping, naturally aligned 16-byte slot. -/
theorem argLocStep_q_stack (locs : Array ArgLoc) (nx nv off : Nat) (h : 8 ≤ nv) :
    let start := alignTo off 16
    argLocStep (locs, nx, nv, off) (.float, 16) =
      (locs.push (.stack start), nx, nv, start + 16) ∧
      off ≤ start ∧ start % 16 = 0 := by
  have hn : ¬nv < 8 := by omega
  refine ⟨by simp [argLocStep, hn], ?_, ?_⟩
  · unfold alignTo
    omega
  · unfold alignTo
    omega

/-- The frame record is 16 bytes: caller SP-relative and callee FP-relative Q slots
name the same address (including modular address arithmetic). -/
theorem qStackAddr_eq (sp fp : BitVec 64) (off : Nat) (h : fp = sp - 16) :
    fp + (16 + BitVec.ofNat 64 off) = sp + BitVec.ofNat 64 off := by
  subst fp
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- A stack argument transfers all 128 bits when call/frame setup preserves the slot. -/
theorem nativeQStackTransfer (ctx : FnCtx) (env : Env) (off : Nat) {src dst : Nat}
    (hs : src < 32) (hd : dst < 32) (caller callee : Arm.ArmState)
    (ha : Arm.CheckSPAlignment caller) (hb : Arm.CheckSPAlignment callee)
    (hfp : regX callee (.x 29) = regX caller .sp - 16) :
    ∃ stored loaded,
      execMInst ctx env (.store .fpuStore128 (.v src) (.spOffset off) trustedFlags) caller =
        some stored ∧
      execMInst ctx env (.load .fpuLoad128 (.v dst) (.fpOffset (16 + (off : Int))) trustedFlags)
        callee = some loaded ∧
      (Arm.read_mem_bytes 16 (regX caller .sp + BitVec.ofNat 64 off) callee =
        Arm.read_mem_bytes 16 (regX caller .sp + BitVec.ofNat 64 off) stored →
        Arm.read_sfp 128 (rnum dst) loaded = Arm.read_sfp 128 (rnum src) caller) := by
  obtain ⟨pc, tmp, hstore⟩ := execMInst_qstore_frame ctx env .sp (.inl rfl)
    (.spOffset off) off hs trustedFlags caller ha rfl
  obtain ⟨pc', tmp', hload⟩ := execMInst_qload_frame ctx env (.x 29) (.inr rfl)
    (.fpOffset (16 + (off : Int))) (16 + (off : Int)) hd trustedFlags callee hb rfl
  have haddr : regX callee (.x 29) + BitVec.ofInt 64 (16 + (off : Int)) =
      regX caller .sp + BitVec.ofNat 64 off := by
    rw [BitVec.ofInt_add]
    exact qStackAddr_eq _ _ off hfp
  rw [haddr] at hload
  refine ⟨_, _, hstore, hload, ?_⟩
  intro hm
  have hreg (a : BitVec 128) :
      Arm.read_sfp 128 (rnum dst) (Arm.w .PC pc' (Arm.write_sfp 128 (rnum dst) a (x16w tmp' callee))) =
        a := by
    simp [Arm.read_sfp, Arm.write_sfp, Arm.r_of_w_different, Arm.r_of_w_same]
  rw [hreg, hm, Arm.read_mem_bytes_of_w]
  exact Arm.read_mem_bytes_of_write_mem_bytes_same (by decide)

/-- Validate the actual native ABI placements and the resulting stack region.
Register-only signatures still need matching parameter and location counts. -/
def nativeQStackLayoutB (sig : Clif.Signature) : Bool :=
  match sig.params.mapM nativeQArgBytes with
  | .error _ => false
  | .ok bytes =>
    match paramLocs sig.params bytes with
    | .error _ => false
    | .ok (locs, area) => nativeQLayoutB sig bytes locs area

/-- A checked layout records the exact locations used by native call lowering. -/
theorem nativeQStackLayoutB_sound {sig : Clif.Signature} (h : nativeQStackLayoutB sig = true) :
    ∃ bytes locs area, sig.params.mapM nativeQArgBytes = .ok bytes ∧
      sigArgLocsWithQMem true sig = .ok (locs, area) ∧
      locs.length = sig.params.length ∧ bytes.length = sig.params.length ∧
      area % 16 = 0 ∧ slotsOk (stackSlots locs bytes) 0 area = true ∧
      locs.all nativeQArgLocB = true := by
  unfold nativeQStackLayoutB at h
  split at h
  · cases h
  · rename_i bytes hb
    split at h
    · cases h
    · rename_i locs area hl
      have hloc : sigArgLocsWithQMem true sig = .ok (locs, area) := by
        simp [sigArgLocsWithQMem, nativeQParamLocs, hb, bind, Except.bind, hl, h, pure, Except.pure]
      simp only [nativeQLayoutB, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨bytes, locs, area, hb, hloc,
        h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Successful native location selection has already run the stack-layout check. -/
theorem nativeQStackLayoutB_complete {sig : Clif.Signature} {locs : List ArgLoc} {area : Nat}
    (h : sigArgLocsWithQMem true sig = .ok (locs, area)) : nativeQStackLayoutB sig = true := by
  unfold nativeQStackLayoutB
  simp only [sigArgLocsWithQMem, if_true] at h
  split
  · rename_i he
    simp [he, bind, Except.bind] at h
  · rename_i bytes hb
    simp only [hb, bind, Except.bind, nativeQParamLocs] at h
    split
    · rename_i he
      simp [he, bind, Except.bind] at h
    · rename_i locs' area' hl
      by_cases hx : nativeQLayoutB sig bytes locs' area' = true
      · exact hx
      · simp [hl, hx, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

/-- Mixed return classes use separate register banks, with one physical pin
per result. In particular none of the ordinary results can use a control register. -/
theorem retRegsC_pins {cs : List RegClass} {nx nv : Nat} {rs : List Reg}
    (h : retRegsC cs nx nv = some rs) :
    rs.length = cs.length ∧ rs.all (fun r => nativeQArgLocB (.reg r)) = true := by
  induction cs generalizing nx nv rs with
  | nil =>
    simp [retRegsC] at h
    subst rs
    simp
  | cons c cs ih =>
    cases c <;> simp only [retRegsC] at h <;> split at h
    all_goals try contradiction
    · rename_i hx
      cases he : retRegsC cs (nx + 1) nv with
      | none => simp [he] at h
      | some rest =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst rs
        have ⟨hlen, hpin⟩ := ih he
        refine ⟨by simp [hlen], ?_⟩
        rw [List.all_cons, hpin, Bool.and_true]
        exact decide_eq_true (show nx < 9 by omega)
    · rename_i hv
      cases he : retRegsC cs nx (nv + 1) with
      | none => simp [he] at h
      | some rest =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst rs
        have ⟨hlen, hpin⟩ := ih he
        refine ⟨by simp [hlen], ?_⟩
        rw [List.all_cons, hpin, Bool.and_true]
        exact decide_eq_true hv

/-- The return placement used by `gen_return` also has exact arity and pins,
including the hidden sret pointer in x8. -/
theorem retRegsK_pins {k : Nat} {cs : List RegClass} {rs : List Reg}
    (h : retRegsK k cs = some rs) :
    rs.length = cs.length ∧ rs.all (fun r => nativeQArgLocB (.reg r)) = true := by
  unfold retRegsK at h
  cases he : retRegsC (cs.take k) 0 0 with
  | none => simp [he] at h
  | some ps =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst rs
    have ⟨hlen, hpin⟩ := retRegsC_pins he
    constructor
    · simp [hlen]
      omega
    · rw [List.all_append, hpin]
      simp [nativeQArgLocB]

/-- A successful native argument-byte check reports the source type's exact
width, including the sixteen bytes of a Q parameter. -/
theorem nativeQArgBytes_eq {p : Clif.AbiParam} {n : Nat} (h : nativeQArgBytes p = .ok n) :
    n = p.ty.bytes := by
  cases ht : p.ty <;> cases hp : p.purpose <;>
    simp [nativeQArgBytes, sigArgBytes, ht, hp, pure, Except.pure,
      Clif.Ty.isVec, Clif.Ty.bytes, Clif.Ty.width, Clif.VShape.width] at h ⊢ <;> omega

/-- The ABI byte schedule has one exact width for every declared parameter. -/
theorem nativeQArgBytes_map {ps : List Clif.AbiParam} {ns : List Nat}
    (h : ps.mapM nativeQArgBytes = .ok ns) : ns = ps.map (·.ty.bytes) := by
  induction ps generalizing ns with
  | nil => exact Except.ok.inj h.symm
  | cons p ps ih =>
    cases hp : nativeQArgBytes p with
    | error e => simp [List.mapM_cons, hp, bind, Except.bind] at h
    | ok n =>
      cases hs : ps.mapM nativeQArgBytes with
      | error e => simp [List.mapM_cons, hp, hs, bind, Except.bind] at h
      | ok sizes =>
        simp [List.mapM_cons, hp, hs, bind, Except.bind, pure, Except.pure] at h
        rw [← h, nativeQArgBytes_eq hp, ih hs]
        rfl

end Backend.Proof
