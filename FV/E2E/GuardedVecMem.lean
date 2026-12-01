import FV.E2E.GuardedFP

namespace Backend.Proof

/-- A canonical Q load retains all 128 result bits and leaves the guarded world unchanged. -/
theorem ss_qLoad {F : BitVec 64 → Prop} {ctx : FnCtx} {i : MInst} {uses : List CV}
    {w : Arm.ArmState} {ops : Array Operand} {fl : Clif.MemFlags} {am : AMode}
    {a : BitVec 64} (hops : i.operands = .ok ops)
    (hic : i.assign (canonRegs ops) = .ok (.load .fpuLoad128 (.v 0) am fl))
    (hdv : ∀ s, defVals ops (canonRegs ops) s = [regVal s (.v 0)])
    (hsw : SameWorld F (placeUses ops (canonRegs ops) uses w) w)
    (herr : Arm.r .ERR w = .None)
    (ha : am.addr ctx 16 (placeUses ops (canonRegs ops) uses w) = a)
    (hav : Avoids F 16 a)
    (hex : let t := placeUses ops (canonRegs ops) uses w
      execMInst ctx env0 (.load .fpuLoad128 (.v 0) am fl) t =
        some (Arm.w .PC (Arm.r .PC t + 4#64)
          (Arm.w (.SFP 0#5) (Arm.read_mem_bytes 16 a t) t))) :
    ∃ w', straightSem F ctx i uses w = some ([Arm.read_mem_bytes 16 a w], w', .next) ∧
      SameWorld F w' w := by
  generalize ht : placeUses ops (canonRegs ops) uses w = t at hsw ha hex
  have hread : Arm.read_mem_bytes 16 a t = Arm.read_mem_bytes 16 a w := by
    have h := ldV_congr .size128 hsw.2.1 hav
    simpa [ldV, ScalarSize.bytes] using h
  let u := Arm.w .PC (Arm.r .PC t + 4#64) (Arm.w (.SFP 0#5) (Arm.read_mem_bytes 16 a t) t)
  have hsame : SameWorld F u w :=
    SameWorld.w_left (by simp [Masked]) (SameWorld.w_left (by simp [Masked]) hsw)
  refine ⟨u, ?_, hsame⟩
  have haccess : ∀ p ∈ (MInst.load .fpuLoad128 (.v 0) am fl).accesses ctx
      (placeUses ops (canonRegs ops) uses w), Avoids F p.2 p.1 := by
    rw [ht]
    intro p hp
    simp [MInst.accesses] at hp
    subst p
    change Avoids F 16 (am.addr ctx 16 t)
    rw [ha]
    exact hav
  rw [straightSem_of hops hic haccess (by rw [ht]; exact hex) ?_ ?_, hdv]
  · simp [u, regVal, rnum, hread]
  · rw [← herr]; exact hsame.1 .ERR (by simp [Masked])
  · exact hsame.2.2

/-- A canonical Q store writes all 128 placed bits and preserves the other world components. -/
theorem ss_qStore {F : BitVec 64 → Prop} {ctx : FnCtx} {i : MInst} {uses : List CV}
    {w : Arm.ArmState} {ops : Array Operand} {fl : Clif.MemFlags} {am : AMode}
    {a : BitVec 64} {v : CV} (hops : i.operands = .ok ops)
    (hic : i.assign (canonRegs ops) = .ok (.store .fpuStore128 (.v 0) am fl))
    (hdv : ∀ s, defVals ops (canonRegs ops) s = [])
    (hsw : SameWorld F (placeUses ops (canonRegs ops) uses w) w)
    (hv : regVal (placeUses ops (canonRegs ops) uses w) (.v 0) = v)
    (herr : Arm.r .ERR w = .None)
    (ha : am.addr ctx 16 (placeUses ops (canonRegs ops) uses w) = a)
    (hav : Avoids F 16 a)
    (hex : let t := placeUses ops (canonRegs ops) uses w
      execMInst ctx env0 (.store .fpuStore128 (.v 0) am fl) t =
        some (Arm.w .PC (Arm.r .PC t + 4#64)
          (Arm.write_mem_bytes 16 a (regVal t (.v 0)) t))) :
    ∃ w', straightSem F ctx i uses w = some ([], w', .next) ∧
      SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  generalize ht : placeUses ops (canonRegs ops) uses w = t at hsw hv ha hex
  let u := Arm.w .PC (Arm.r .PC t + 4#64) (Arm.write_mem_bytes 16 a v t)
  have hsame : SameWorld F u (Arm.write_mem_bytes 16 a v w) :=
    SameWorld.w_left (by simp [Masked]) (SameWorld.write_mem_bytes hsw _ _ _)
  refine ⟨u, ?_, hsame⟩
  have haccess : ∀ p ∈ (MInst.store .fpuStore128 (.v 0) am fl).accesses ctx
      (placeUses ops (canonRegs ops) uses w), Avoids F p.2 p.1 := by
    rw [ht]
    intro p hp
    simp [MInst.accesses] at hp
    subst p
    change Avoids F 16 (am.addr ctx 16 t)
    rw [ha]
    exact hav
  have hex' : execMInst ctx env0 (.store .fpuStore128 (.v 0) am fl)
      (placeUses ops (canonRegs ops) uses w) = some u := by
    rw [ht]
    dsimp only at hex ⊢
    rwa [hv] at hex
  rw [straightSem_of hops hic haccess hex' ?_ ?_, hdv]
  · rw [hsame.1 .ERR (by simp [Masked]), Arm.r_of_write_mem_bytes, herr]
  · rw [hsame.2.2, Arm.write_mem_bytes_program]

end Backend.Proof
