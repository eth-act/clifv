import FV.Backend.Isel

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

end Backend.Proof
