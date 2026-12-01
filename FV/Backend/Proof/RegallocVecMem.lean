import FV.Backend.Proof.RegallocMemFP

namespace Backend.Proof

/-- A Q load with checked physical execution agrees with the canonical allocation on all
128 data bits, and changes neither caller-frame bytes nor another allocatable register. -/
theorem qLoad_core {F : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {d : Nat} (hd : d < 32)
    {am amC : AMode} {fl : Clif.MemFlags} {s t : Arm.ArmState} (hw : SameWorld F s t)
    {a : BitVec 64} (hav : Avoids F 16 a) {pc pcC : BitVec 64} {o oC : Option (BitVec 64)}
    (hS : execMInst ctx env (.load .fpuLoad128 (.v d) am fl) s =
      some (fldPost s pc d (Arm.read_mem_bytes 16 a s) o))
    (hC : execMInst ctx env0 (.load .fpuLoad128 (.v 0) amC fl) t =
      some (fldPost t pcC 0 (Arm.read_mem_bytes 16 a t) oC)) :
    ∃ S T, execMInst ctx env (.load .fpuLoad128 (.v d) am fl) s = some S ∧
      execMInst ctx env0 (.load .fpuLoad128 (.v 0) amC fl) t = some T ∧
      SameWorld F S T ∧ FrameKeep F s S ∧ regVal S (.v d) = regVal T (.v 0) ∧
      ∀ r, r.allocatable = true → r ≠ .v d → regVal S r = regVal s r := by
  obtain ⟨hsp, hmem, hreg, hother⟩ := fldPost_facts s pc hd (Arm.read_mem_bytes 16 a s) o
  obtain ⟨-, -, hregC, -⟩ := fldPost_facts t pcC (a := 0) (by decide) (Arm.read_mem_bytes 16 a t) oC
  refine ⟨_, _, hS, hC, fldPost_sw hw _ _ _ _ _ _, ⟨hsp, ?_, ?_⟩, ?_, hother⟩
  · intro x _
    rw [hmem]
  · simp only [fldPost]
    rw [Arm.r_of_w_different (by simp), Arm.r_of_w_different (by simp), x16w_x29]
  · rw [hreg, hregC, read_mem_bytes_sameWorld hw hav]

/-- A Q store writes the same full payload under checked and canonical allocation, does not
write the protected frame, and preserves every allocatable register. -/
theorem qStore_core {F : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {d : Nat}
    {am amC : AMode} {fl : Clif.MemFlags} {s t : Arm.ArmState} (hw : SameWorld F s t)
    {a : BitVec 64} (hav : Avoids F 16 a) {v : CV}
    {pc pcC : BitVec 64} {o oC : Option (BitVec 64)}
    (hS : execMInst ctx env (.store .fpuStore128 (.v d) am fl) s =
      some (Arm.w .PC pc (Arm.write_mem_bytes 16 a v (x16w o s))))
    (hC : execMInst ctx env0 (.store .fpuStore128 (.v 0) amC fl) t =
      some (Arm.w .PC pcC (Arm.write_mem_bytes 16 a v (x16w oC t)))) :
    ∃ S T, execMInst ctx env (.store .fpuStore128 (.v d) am fl) s = some S ∧
      execMInst ctx env0 (.store .fpuStore128 (.v 0) amC fl) t = some T ∧
      SameWorld F S T ∧ FrameKeep F s S ∧
      ∀ r, r.allocatable = true → regVal S r = regVal s r := by
  refine ⟨_, _, hS, hC, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact SameWorld.w_right (by simp [Masked]) (SameWorld.w_left (by simp [Masked])
      (SameWorld.write_mem_bytes (sameWorld_x16w o oC hw) _ _ _))
  · simp only [spOf]
    rw [Arm.r_of_w_different (by simp), Arm.r_of_write_mem_bytes]
    exact (x16w_facts o s).2.2.2.2
  · intro x hx
    rw [Arm.ArmState.mem_w_eq_mem,
      mem_write_mem_bytes_ne _ _ _ _ _ (fun k hk e => hav k hk (e ▸ hx)), (x16w_facts o s).2.2.2.1]
  · rw [Arm.r_of_w_different (by simp), Arm.r_of_write_mem_bytes, x16w_x29]
  · intro r hr
    rcases allocatable_cases hr with ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
    · have h16 : rnum k ≠ 16#5 := rnum_ne (a := k) (b := 16) (by omega) (by omega) (by omega)
      cases o <;> simp [regVal, x16w, Arm.r_of_w_different, Arm.r_of_write_mem_bytes, h16]
    · cases o <;> simp [regVal, x16w, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]

end Backend.Proof
