import FV.Backend.Proof.RegallocMemFP
import FV.Backend.Proof.IselVecMemArm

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

/-- The checked two-operand assignment places the base in a GPR and the result in a
SIMD register. A one-base address computation therefore survives arbitrary allocation. -/
theorem corr_qLoad1 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n : Nat)
    (fl : Clif.MemFlags) (A : Reg → AMode) (g : BitVec 64 → BitVec 64)
    (hA : ∀ (e : Env) (r b : Nat), r < 32 → b < 29 → ∀ s,
      ∃ pc o, execMInst ctx e (.load .fpuLoad128 (.v r) (A (.x b)) fl) s =
        some (fldPost s pc r (Arm.read_mem_bytes 16 (g (Arm.r (.GPR (rnum b)) s)) s) o))
    (hg : ∀ b s, (A (.x b)).addr ctx 16 s = g (Arm.r (.GPR (rnum b)) s)) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (A (r.getD 1 .xzr)) fl) := by
  intro regs s w t' ha hw _ hacc hex _
  have hs := ha.size
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
  have hf := ha.fits
  obtain ⟨r0, r1, rfl⟩ := regs2 hs
  simp [RegFits] at hf
  rcases hf with ⟨⟨n0, rfl, hn0⟩, ⟨n1, rfl, hn1⟩⟩
  have hcanon : canonRegs #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩] =
      #[.v 0, .x 1] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  let t := Arm.w (.GPR 1#5) (Arm.r (.GPR (rnum n1)) s) w
  have ht : placeUses #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (canonRegs #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩])
      (useVals #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩] #[.v n0, .x n1] s) w = t := by
    simp [placeUses, useVals, hcanon, Operand.isUse, lo64, regVal, rnum, t]
  rw [ht, hcanon] at hex hacc
  rw [hcanon]
  have hw' : SameWorld F s t := SameWorld.w_right (by simp [Masked]) hw
  have haddr : g (Arm.r (.GPR (rnum 1)) t) = g (Arm.r (.GPR (rnum n1)) s) := by
    simp [t, rnum]
  have hav : Avoids F 16 (g (Arm.r (.GPR (rnum n1)) s)) := by
    have h := hacc ((A (.x 1)).addr ctx 16 t, 16) (by simp [MInst.accesses, LoadOp.bytes])
    rwa [hg, haddr] at h
  obtain ⟨_, _, hS⟩ := hA env n0 n1 hn0 hn1.1 s
  obtain ⟨_, _, hC⟩ := hA env0 0 1 (by decide) (by decide) t
  rw [haddr] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hV, hOther⟩ := qLoad_core hn0 hw' hav hS hC
  change execMInst ctx env0 (.load .fpuLoad128 (.v 0) (A (.x 1)) fl) t = some t' at hex
  rw [ht] at hex
  cases hex
  refine ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef, hV], ?_⟩
  intro r hr hnd
  exact hOther r hr (fun e => hnd ⟨⟨d, .float, .def, .late, .reg⟩, .v n0⟩ (by simp) rfl e.symm)

/-- A checked allocated Q load with an encodable scaled displacement refines its canonical run. -/
theorem corr_qLoad_unsigned (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n off : Nat)
    (fl : Clif.MemFlags) (hmod : off % 16 = 0) (hmax : off / 16 < 4096) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (.unsignedOffset (r.getD 1 .xzr) off) fl) := by
  refine corr_qLoad1 F ctx env d n fl (fun b => .unsignedOffset b off)
    (fun x => x + BitVec.ofNat 64 off) ?_ (fun _ _ => rfl)
  intro e rd rn hd hb s
  exact ⟨Arm.read_pc s + 4#64, none, execMInst_qload_unsigned ctx e hd (by omega) hmod hmax fl s⟩

/-- A checked allocated Q load with a signed unscaled displacement refines its canonical run. -/
theorem corr_qLoad_unscaled (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n : Nat)
    (off : Int) (fl : Clif.MemFlags) (hmin : -256 ≤ off) (hmax : off < 256) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (.unscaled (r.getD 1 .xzr) off) fl) := by
  refine corr_qLoad1 F ctx env d n fl (fun b => .unscaled b off)
    (fun x => x + BitVec.ofInt 64 off) ?_ (fun _ _ => rfl)
  intro e rd rn hd hb s
  exact ⟨Arm.read_pc s + 4#64, none, execMInst_qload_unscaled ctx e hd (by omega) hmin hmax fl s⟩

/-- A checked one-base Q store transfers the same 128-bit value as its canonical run. -/
theorem corr_qStore1 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n : Nat)
    (fl : Clif.MemFlags) (A : Reg → AMode) (g : BitVec 64 → BitVec 64)
    (hA : ∀ (e : Env) (r b : Nat), r < 32 → b < 29 → ∀ s,
      ∃ pc o, execMInst ctx e (.store .fpuStore128 (.v r) (A (.x b)) fl) s =
        some (Arm.w .PC pc (Arm.write_mem_bytes 16 (g (Arm.r (.GPR (rnum b)) s))
          (regVal s (.v r)) (x16w o s))))
    (hg : ∀ b s, (A (.x b)).addr ctx 16 s = g (Arm.r (.GPR (rnum b)) s)) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (A (r.getD 1 .xzr)) fl) := by
  intro regs s w t' ha hw _ hacc hex _
  have hs := ha.size
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
  have hf := ha.fits
  obtain ⟨r0, r1, rfl⟩ := regs2 hs
  simp [RegFits] at hf
  rcases hf with ⟨⟨n0, rfl, hn0⟩, ⟨n1, rfl, hn1⟩⟩
  have hcanon : canonRegs #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩] =
      #[.v 0, .x 1] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  let t := Arm.w (.GPR 1#5) (Arm.r (.GPR (rnum n1)) s)
    (Arm.w (.SFP 0#5) (regVal s (.v n0)) w)
  have ht : placeUses #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (canonRegs #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩])
      (useVals #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩] #[.v n0, .x n1] s) w = t := by
    simp [placeUses, useVals, hcanon, Operand.isUse, lo64, regVal, rnum, t]
  rw [ht, hcanon] at hex hacc
  rw [hcanon]
  have hw' : SameWorld F s t := SameWorld.w_right (by simp [Masked])
    (SameWorld.w_right (by simp [Masked]) hw)
  have haddr : g (Arm.r (.GPR (rnum 1)) t) = g (Arm.r (.GPR (rnum n1)) s) := by
    simp [t, rnum]
  have hv : regVal t (.v 0) = regVal s (.v n0) := by
    simp [t, regVal, rnum]
  have hav : Avoids F 16 (g (Arm.r (.GPR (rnum n1)) s)) := by
    have h := hacc ((A (.x 1)).addr ctx 16 t, 16) (by simp [MInst.accesses, StoreOp.bytes])
    rwa [hg, haddr] at h
  obtain ⟨_, _, hS⟩ := hA env n0 n1 hn0 hn1.1 s
  obtain ⟨_, _, hC⟩ := hA env0 0 1 (by decide) (by decide) t
  rw [haddr, hv] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hOther⟩ := qStore_core hw' hav hS hC
  change execMInst ctx env0 (.store .fpuStore128 (.v 0) (A (.x 1)) fl) t = some t' at hex
  rw [ht] at hex
  cases hex
  exact ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef], fun r hr _ => hOther r hr⟩

/-- Checked allocation correspondence for a Q store with a scaled immediate. -/
theorem corr_qStore_unsigned (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n off : Nat)
    (fl : Clif.MemFlags) (hmod : off % 16 = 0) (hmax : off / 16 < 4096) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (.unsignedOffset (r.getD 1 .xzr) off) fl) := by
  refine corr_qStore1 F ctx env d n fl (fun b => .unsignedOffset b off)
    (fun x => x + BitVec.ofNat 64 off) ?_ (fun _ _ => rfl)
  intro e rd rn hd hb s
  exact ⟨Arm.read_pc s + 4#64, none, execMInst_qstore_unsigned ctx e hd (by omega) hmod hmax fl s⟩

/-- Checked allocation correspondence for a Q store with a signed unscaled immediate. -/
theorem corr_qStore_unscaled (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n : Nat)
    (off : Int) (fl : Clif.MemFlags) (hmin : -256 ≤ off) (hmax : off < 256) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (.unscaled (r.getD 1 .xzr) off) fl) := by
  refine corr_qStore1 F ctx env d n fl (fun b => .unscaled b off)
    (fun x => x + BitVec.ofInt 64 off) ?_ (fun _ _ => rfl)
  intro e rd rn hd hb s
  exact ⟨Arm.read_pc s + 4#64, none, execMInst_qstore_unscaled ctx e hd (by omega) hmin hmax fl s⟩

/-- A checked indexed Q load preserves the base and index values across allocations. -/
theorem corr_qLoad2 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) (A : Reg → Reg → AMode) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hA : ∀ (e : Env) (r b j : Nat), r < 32 → b < 29 → j < 29 → ∀ s,
      ∃ pc o, execMInst ctx e (.load .fpuLoad128 (.v r) (A (.x b) (.x j)) fl) s =
        some (fldPost s pc r (Arm.read_mem_bytes 16 (g (Arm.r (.GPR (rnum b)) s) (Arm.r (.GPR (rnum j)) s)) s) o))
    (hg : ∀ b j s, (A (.x b) (.x j)).addr ctx 16 s = g (Arm.r (.GPR (rnum b)) s) (Arm.r (.GPR (rnum j)) s)) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (A (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  intro regs s w t' ha hw _ hacc hex _
  have hs := ha.size
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
  have hf := ha.fits
  obtain ⟨r0, r1, r2, rfl⟩ := regs3 hs
  simp [RegFits] at hf
  rcases hf with ⟨⟨n0, rfl, hn0⟩, ⟨n1, rfl, hn1⟩, ⟨n2, rfl, hn2⟩⟩
  have hcanon : canonRegs #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩] =
      #[.v 0, .x 1, .x 2] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  let t := Arm.w (.GPR 2#5) (Arm.r (.GPR (rnum n2)) s)
    (Arm.w (.GPR 1#5) (Arm.r (.GPR (rnum n1)) s) w)
  have ht : placeUses #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (canonRegs #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩])
      (useVals #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩] #[.v n0, .x n1, .x n2] s) w = t := by
    simp [placeUses, useVals, hcanon, Operand.isUse, lo64, regVal, rnum, t]
  rw [ht, hcanon] at hex hacc
  rw [hcanon]
  have hw' : SameWorld F s t := SameWorld.w_right (by simp [Masked])
    (SameWorld.w_right (by simp [Masked]) hw)
  have haddr : g (Arm.r (.GPR (rnum 1)) t) (Arm.r (.GPR (rnum 2)) t) = g (Arm.r (.GPR (rnum n1)) s) (Arm.r (.GPR (rnum n2)) s) := by
    simp [t, rnum]
  have hav : Avoids F 16 (g (Arm.r (.GPR (rnum n1)) s) (Arm.r (.GPR (rnum n2)) s)) := by
    have h := hacc ((A (.x 1) (.x 2)).addr ctx 16 t, 16) (by simp [MInst.accesses, LoadOp.bytes])
    rwa [hg, haddr] at h
  obtain ⟨_, _, hS⟩ := hA env n0 n1 n2 hn0 hn1.1 hn2.1 s
  obtain ⟨_, _, hC⟩ := hA env0 0 1 2 (by decide) (by decide) (by decide) t
  rw [haddr] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hV, hOther⟩ := qLoad_core hn0 hw' hav hS hC
  change execMInst ctx env0 (.load .fpuLoad128 (.v 0) (A (.x 1) (.x 2)) fl) t = some t' at hex
  rw [ht] at hex
  cases hex
  refine ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef, hV], ?_⟩
  intro r hr hnd
  exact hOther r hr (fun e => hnd ⟨⟨d, .float, .def, .late, .reg⟩, .v n0⟩ (by simp) rfl e.symm)

/-- A checked indexed Q store preserves both address components and all payload bits. -/
theorem corr_qStore2 (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) (A : Reg → Reg → AMode) (g : BitVec 64 → BitVec 64 → BitVec 64)
    (hA : ∀ (e : Env) (r b j : Nat), r < 32 → b < 29 → j < 29 → ∀ s,
      ∃ pc o, execMInst ctx e (.store .fpuStore128 (.v r) (A (.x b) (.x j)) fl) s =
        some (Arm.w .PC pc (Arm.write_mem_bytes 16 (g (Arm.r (.GPR (rnum b)) s) (Arm.r (.GPR (rnum j)) s))
          (regVal s (.v r)) (x16w o s))))
    (hg : ∀ b j s, (A (.x b) (.x j)).addr ctx 16 s = g (Arm.r (.GPR (rnum b)) s) (Arm.r (.GPR (rnum j)) s)) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (A (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  intro regs s w t' ha hw _ hacc hex _
  have hs := ha.size
  simp only [List.size_toArray, List.length_cons, List.length_nil] at hs
  have hf := ha.fits
  obtain ⟨r0, r1, r2, rfl⟩ := regs3 hs
  simp [RegFits] at hf
  rcases hf with ⟨⟨n0, rfl, hn0⟩, ⟨n1, rfl, hn1⟩, ⟨n2, rfl, hn2⟩⟩
  have hcanon : canonRegs #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩] =
      #[.v 0, .x 1, .x 2] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  let t := Arm.w (.GPR 2#5) (Arm.r (.GPR (rnum n2)) s)
    (Arm.w (.GPR 1#5) (Arm.r (.GPR (rnum n1)) s)
      (Arm.w (.SFP 0#5) (regVal s (.v n0)) w))
  have ht : placeUses #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩]
      (canonRegs #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩])
      (useVals #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩, ⟨m, .int, .use, .early, .reg⟩] #[.v n0, .x n1, .x n2] s) w = t := by
    simp [placeUses, useVals, hcanon, Operand.isUse, lo64, regVal, rnum, t]
  rw [ht, hcanon] at hex hacc
  rw [hcanon]
  have hw' : SameWorld F s t := SameWorld.w_right (by simp [Masked])
    (SameWorld.w_right (by simp [Masked]) (SameWorld.w_right (by simp [Masked]) hw))
  have haddr : g (Arm.r (.GPR (rnum 1)) t) (Arm.r (.GPR (rnum 2)) t) = g (Arm.r (.GPR (rnum n1)) s) (Arm.r (.GPR (rnum n2)) s) := by
    simp [t, rnum]
  have hv : regVal t (.v 0) = regVal s (.v n0) := by
    simp [t, regVal, rnum]
  have hav : Avoids F 16 (g (Arm.r (.GPR (rnum n1)) s) (Arm.r (.GPR (rnum n2)) s)) := by
    have h := hacc ((A (.x 1) (.x 2)).addr ctx 16 t, 16) (by simp [MInst.accesses, StoreOp.bytes])
    rwa [hg, haddr] at h
  obtain ⟨_, _, hS⟩ := hA env n0 n1 n2 hn0 hn1.1 hn2.1 s
  obtain ⟨_, _, hC⟩ := hA env0 0 1 2 (by decide) (by decide) (by decide) t
  rw [haddr, hv] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hOther⟩ := qStore_core hw' hav hS hC
  change execMInst ctx env0 (.store .fpuStore128 (.v 0) (A (.x 1) (.x 2)) fl) t = some t' at hex
  rw [ht] at hex
  cases hex
  exact ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef], fun r hr _ => hOther r hr⟩

/-- Checked allocation correspondence for a load with a byte Q index. -/
theorem corr_qLoad_reg (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (.regReg (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  refine corr_qLoad2 F ctx env d n m fl AMode.regReg (fun b j => b + j) ?_ (fun _ _ _ => rfl)
  intro e rd rn rm hd hn hm s
  have h := execMInst_qload_reg ctx e hd (by omega : rn < 31) (by omega : rm < 31) fl s
  have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
  refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
  rw [h]
  simp [fldPost, x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, h31,
    Arm.read_gpr, Arm.write_pc, Arm.write_sfp, Arm.decode_reg_extend, uxtx_shift]
  rfl

/-- Checked allocation correspondence for a load with a scaled Q index. -/
theorem corr_qLoad_scaled (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) (.regScaled (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  refine corr_qLoad2 F ctx env d n m fl AMode.regScaled (fun b j => b + (j <<< 4)) ?_ (fun _ _ _ => rfl)
  intro e rd rn rm hd hn hm s
  have h := execMInst_qload_scaled ctx e hd (by omega : rn < 31) (by omega : rm < 31) fl s
  have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
  refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
  rw [h]
  simp [fldPost, x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, h31,
    Arm.read_gpr, Arm.write_pc, Arm.write_sfp, Arm.decode_reg_extend, uxtx_shift]
  rfl

/-- Checked allocation correspondence for a store with a byte Q index. -/
theorem corr_qStore_reg (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (.regReg (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  refine corr_qStore2 F ctx env d n m fl AMode.regReg (fun b j => b + j) ?_ (fun _ _ _ => rfl)
  intro e rd rn rm hd hn hm s
  have h := execMInst_qstore_reg ctx e hd (by omega : rn < 31) (by omega : rm < 31) fl s
  have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
  refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
  simpa [fldPost, x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, h31,
    Arm.read_gpr, Arm.write_pc, Arm.read_sfp, Arm.decode_reg_extend, uxtx_shift, regVal] using h

/-- Checked allocation correspondence for a store with a scaled Q index. -/
theorem corr_qStore_scaled (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) (.regScaled (r.getD 1 .xzr) (r.getD 2 .xzr)) fl) := by
  refine corr_qStore2 F ctx env d n m fl AMode.regScaled (fun b j => b + (j <<< 4)) ?_ (fun _ _ _ => rfl)
  intro e rd rn rm hd hn hm s
  have h := execMInst_qstore_scaled ctx e hd (by omega : rn < 31) (by omega : rm < 31) fl s
  have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
  refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
  simpa [fldPost, x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, h31,
    Arm.read_gpr, Arm.write_pc, Arm.read_sfp, Arm.decode_reg_extend, uxtx_shift, regVal] using h

/-- Checked allocation preserves the load address for either 32-bit index extension. -/
theorem corr_qLoad_extended (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) (e : ExtendOp) (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr)
        (if scaled then .regScaledExtended (r.getD 1 .xzr) (r.getD 2 .xzr) e
         else .regExtended (r.getD 1 .xzr) (r.getD 2 .xzr) e) fl) := by
  refine corr_qLoad2 F ctx env d n m fl
    (fun b j => if scaled then .regScaledExtended b j e else .regExtended b j e)
    (fun b j => b + Arm.extend_reg j (Arm.decode_reg_extend e.bits) (if scaled then 4 else 0)) ?_ ?_
  · intro env' rd rn rm hd hn hm s
    have h := execMInst_qload_extended ctx env' hd (by omega : rn < 31) (by omega : rm < 31) e he scaled fl s
    have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [h]
    cases scaled <;> simp [fldPost, x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr,
      h31, Arm.read_gpr, Arm.write_pc, Arm.write_sfp] <;> rfl
  · intro b j s
    cases scaled <;> rfl

/-- Checked allocation preserves the store address for either 32-bit index extension. -/
theorem corr_qStore_extended (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (d n m : Nat)
    (fl : Clif.MemFlags) (e : ExtendOp) (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩, ⟨n, .int, .use, .early, .reg⟩,
      ⟨m, .int, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr)
        (if scaled then .regScaledExtended (r.getD 1 .xzr) (r.getD 2 .xzr) e
         else .regExtended (r.getD 1 .xzr) (r.getD 2 .xzr) e) fl) := by
  refine corr_qStore2 F ctx env d n m fl
    (fun b j => if scaled then .regScaledExtended b j e else .regExtended b j e)
    (fun b j => b + Arm.extend_reg j (Arm.decode_reg_extend e.bits) (if scaled then 4 else 0)) ?_ ?_
  · intro env' rd rn rm hd hn hm s
    have h := execMInst_qstore_extended ctx env' hd (by omega : rn < 31) (by omega : rm < 31) e he scaled fl s
    have h31 : rnum rm ≠ 31#5 := rnum_ne (by omega) (by decide) (by omega)
    refine ⟨Arm.read_pc s + 4#64, none, ?_⟩
    rw [h]
    cases scaled <;> simp [x16w, Arm.LDST.Reg_offset.value, Arm.read_gpr_zr,
      h31, Arm.read_gpr, Arm.read_sfp, Arm.write_pc, regVal] <;> rfl
  · intro b j s
    cases scaled <;> rfl

/-- Checked allocation cannot change a frame-relative Q load's base or displacement. -/
theorem corr_qLoad_frame (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env)
    (d : Nat) (fl : Clif.MemFlags) (am : AMode) (b : Reg) (off : Int)
    (hb : b = .sp ∨ b = .x 29)
    (hf : memFinalize ctx am 16 = memFinalize ctx (.regOffset b off) 16)
    (haddr : ∀ s, am.addr ctx 16 s = regX s b + BitVec.ofInt 64 off) :
    Corr F ctx env #[⟨d, .float, .def, .late, .reg⟩]
      (fun r => .load .fpuLoad128 (r.getD 0 .xzr) am fl) := by
  intro regs s w t' ha hw hal hacc hex _
  have hf' := ha.fits
  obtain ⟨r, rfl⟩ := regs1 ha.size
  simp [RegFits] at hf'
  obtain ⟨rd, rfl, hd⟩ := hf'
  have hc : canonRegs #[⟨d, .float, .def, .late, .reg⟩] = #[.v 0] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  have hp : placeUses #[⟨d, .float, .def, .late, .reg⟩]
      (canonRegs #[⟨d, .float, .def, .late, .reg⟩])
      (useVals #[⟨d, .float, .def, .late, .reg⟩] #[.v rd] s) w = w := by
    simp [hc, placeUses, useVals, Operand.isUse]
  rw [hp, hc] at hex hacc
  rw [hc]
  have ha' : Arm.CheckSPAlignment w :=
    align_of_spEq (sw_r_eq hw (f := .GPR 31#5) (by simp [Masked])) hal
  have hbase : regX w b = regX s b := by
    rcases hb with rfl | rfl
    · exact sw_r_eq hw (f := .GPR 31#5) (by simp [Masked])
    · exact sw_r_eq hw (f := .GPR 29#5) (by simp [Masked])
  have hav : Avoids F 16 (regX s b + BitVec.ofInt 64 off) := by
    have h := hacc (am.addr ctx 16 w, 16) (by simp [MInst.accesses, LoadOp.bytes])
    rwa [haddr, hbase] at h
  obtain ⟨_, _, hS⟩ := execMInst_qload_frame ctx env b hb am off hd fl s hal hf
  obtain ⟨_, _, hC⟩ := execMInst_qload_frame ctx env0 b hb am off (rd := 0) (by decide) fl w ha' hf
  rw [hbase] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hV, hOther⟩ := qLoad_core hd hw hav hS hC
  change execMInst ctx env0 (.load .fpuLoad128 (.v 0) am fl) w = some t' at hex
  rw [ht] at hex
  cases hex
  refine ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef, hV], ?_⟩
  intro r hr hnd
  exact hOther r hr (fun e => hnd ⟨⟨d, .float, .def, .late, .reg⟩, .v rd⟩ (by simp) rfl e.symm)

/-- Checked allocation of a frame-relative Q store changes only the selected payload register. -/
theorem corr_qStore_frame (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env)
    (d : Nat) (fl : Clif.MemFlags) (am : AMode) (b : Reg) (off : Int)
    (hb : b = .sp ∨ b = .x 29)
    (hf : memFinalize ctx am 16 = memFinalize ctx (.regOffset b off) 16)
    (haddr : ∀ s, am.addr ctx 16 s = regX s b + BitVec.ofInt 64 off) :
    Corr F ctx env #[⟨d, .float, .use, .early, .reg⟩]
      (fun r => .store .fpuStore128 (r.getD 0 .xzr) am fl) := by
  intro regs s w t' ha hw hal hacc hex _
  have hf' := ha.fits
  obtain ⟨r, rfl⟩ := regs1 ha.size
  simp [RegFits] at hf'
  obtain ⟨rd, rfl, hd⟩ := hf'
  have hc : canonRegs #[⟨d, .float, .use, .early, .reg⟩] = #[.v 0] := by
    simp [canonRegs, canonReg, canonBase, List.range_succ]
  let t := Arm.w (.SFP 0#5) (regVal s (.v rd)) w
  have hp : placeUses #[⟨d, .float, .use, .early, .reg⟩]
      (canonRegs #[⟨d, .float, .use, .early, .reg⟩])
      (useVals #[⟨d, .float, .use, .early, .reg⟩] #[.v rd] s) w = t := by
    simp [hc, placeUses, useVals, Operand.isUse, regVal, rnum, t]
  rw [hp, hc] at hex hacc
  rw [hc]
  have hw' : SameWorld F s t := SameWorld.w_right (by simp [Masked]) hw
  have ha' : Arm.CheckSPAlignment t :=
    align_of_spEq (sw_r_eq hw' (f := .GPR 31#5) (by simp [Masked])) hal
  have hbase : regX t b = regX s b := by
    rcases hb with rfl | rfl
    · exact sw_r_eq hw' (f := .GPR 31#5) (by simp [Masked])
    · exact sw_r_eq hw' (f := .GPR 29#5) (by simp [Masked])
  have hav : Avoids F 16 (regX s b + BitVec.ofInt 64 off) := by
    have h := hacc (am.addr ctx 16 t, 16) (by simp [MInst.accesses, StoreOp.bytes])
    rwa [haddr, hbase] at h
  have hv : Arm.read_sfp 128 (rnum 0) t = Arm.read_sfp 128 (rnum rd) s := by
    simp [t, Arm.read_sfp, regVal, rnum]
  obtain ⟨_, _, hS⟩ := execMInst_qstore_frame ctx env b hb am off hd fl s hal hf
  obtain ⟨_, _, hC⟩ := execMInst_qstore_frame ctx env0 b hb am off (rd := 0) (by decide) fl t ha' hf
  rw [hbase, hv] at hC
  obtain ⟨S, T, hs, ht, hW, hF, hOther⟩ := qStore_core hw' hav hS hC
  change execMInst ctx env0 (.store .fpuStore128 (.v 0) am fl) t = some t' at hex
  rw [ht] at hex
  cases hex
  exact ⟨S, hs, hW, hF, by simp [defVals, Operand.isDef], fun r hr _ => hOther r hr⟩

/-- `Corr` gives the existing checked operand contract directly for the canonical
straight-line semantics, without consulting the scalar form whitelist. -/
theorem os_of_straight_corr {F : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} {i : MInst}
    {ops : Array Operand} (hops : i.operands = .ok ops) (mk : Array Reg → MInst)
    (hmk : ∀ regs : Array Reg, regs.size = ops.size → i.assign regs = .ok (mk regs))
    (hcl : i.clobbers = []) (hc : Corr F ctx env ops mk) :
    OperandsSound F (execMInst ctx env) (straightSem F ctx) i := by
  intro c wh ops' regs i' s w outs w' hops' hst hasg hw hal _ hsem
  rw [hops] at hops'
  cases hops'
  have ha := allocOk_of_checkStatic hst
  rw [hmk regs ha.size] at hasg
  cases hasg
  simp only [straightSem, hops, hmk _ (canonRegs_size ops)] at hsem
  split at hsem
  · rename_i hacc
    split at hsem
    · rename_i t' ht
      split at hsem
      · rename_i herr
        simp only [Option.some.injEq, Prod.mk.injEq] at hsem
        obtain ⟨rfl, rfl, -⟩ := hsem
        obtain ⟨s', hs', hW, hK, hD, hO⟩ := hc regs s w t' ha hw hal hacc ht herr.1
        refine ⟨s', hs', hW, hK, ?_, fun r hr hnd _ => hO r hr hnd, fun r hr => by simp [hcl] at hr⟩
        intro p hp
        rw [defRegs, ← hD, defVals] at hp
        exact (mem_zip_map hp).symm
      · simp at hsem
    · simp at hsem
  · simp at hsem

/-- Address modes that the native Q rules may emit with virtual integer operands. -/
inductive QMemAddr : AMode → Prop where
  | slot (off : Int) : QMemAddr (.slotOffset off)
  | sp (off : Int) : QMemAddr (.spOffset off)
  | fp (off : Int) : QMemAddr (.fpOffset off)
  | unscaled (n : Nat) (off : Int) : -256 ≤ off → off < 256 →
      QMemAddr (.unscaled (.vreg n .int) off)
  | unsigned (n off : Nat) : off % 16 = 0 → off / 16 < 4096 →
      QMemAddr (.unsignedOffset (.vreg n .int) off)
  | reg (n m : Nat) : QMemAddr (.regReg (.vreg n .int) (.vreg m .int))
  | scaled (n m : Nat) : QMemAddr (.regScaled (.vreg n .int) (.vreg m .int))
  | extended (n m : Nat) (e : ExtendOp) : e = .uxtw ∨ e = .sxtw →
      QMemAddr (.regExtended (.vreg n .int) (.vreg m .int) e)
  | scaledExtended (n m : Nat) (e : ExtendOp) : e = .uxtw ∨ e = .sxtw →
      QMemAddr (.regScaledExtended (.vreg n .int) (.vreg m .int) e)

/-- Every native Q load address mode satisfies the existing operand-checker contract. -/
theorem os_qLoad {F : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} (d : Nat)
    (fl : Clif.MemFlags) {am : AMode} (h : QMemAddr am) :
    OperandsSound F (execMInst ctx env) (straightSem F ctx) (.load .fpuLoad128 (.vreg d .float) am fl) := by
  cases h
  case slot off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_frame F ctx env d fl (.slotOffset off) .sp (off + ctx.slotBase) (.inl rfl) rfl (fun _ => rfl))
    assign_tac
  case sp off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_frame F ctx env d fl (.spOffset off) .sp off (.inl rfl) rfl (fun _ => rfl))
    assign_tac
  case fp off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_frame F ctx env d fl (.fpOffset off) (.x 29) off (.inr rfl) rfl (fun _ => rfl))
    assign_tac
  case unscaled n off hlo hhi =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_unscaled F ctx env d n off fl hlo hhi)
    assign_tac
  case unsigned n off hm hq =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_unsigned F ctx env d n off fl hm hq)
    assign_tac
  case reg n m =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_reg F ctx env d n m fl)
    assign_tac
  case scaled n m =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_scaled F ctx env d n m fl)
    assign_tac
  case extended n m e he =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_extended F ctx env d n m fl e he false)
    assign_tac
  case scaledExtended n m e he =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qLoad_extended F ctx env d n m fl e he true)
    assign_tac

/-- Every native Q store address mode satisfies the existing operand-checker contract. -/
theorem os_qStore {F : BitVec 64 → Prop} {ctx : FnCtx} {env : Env} (d : Nat)
    (fl : Clif.MemFlags) {am : AMode} (h : QMemAddr am) :
    OperandsSound F (execMInst ctx env) (straightSem F ctx) (.store .fpuStore128 (.vreg d .float) am fl) := by
  cases h
  case slot off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_frame F ctx env d fl (.slotOffset off) .sp (off + ctx.slotBase) (.inl rfl) rfl (fun _ => rfl))
    assign_tac
  case sp off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_frame F ctx env d fl (.spOffset off) .sp off (.inl rfl) rfl (fun _ => rfl))
    assign_tac
  case fp off =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_frame F ctx env d fl (.fpOffset off) (.x 29) off (.inr rfl) rfl (fun _ => rfl))
    assign_tac
  case unscaled n off hlo hhi =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_unscaled F ctx env d n off fl hlo hhi)
    assign_tac
  case unsigned n off hm hq =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_unsigned F ctx env d n off fl hm hq)
    assign_tac
  case reg n m =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_reg F ctx env d n m fl)
    assign_tac
  case scaled n m =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_scaled F ctx env d n m fl)
    assign_tac
  case extended n m e he =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_extended F ctx env d n m fl e he false)
    assign_tac
  case scaledExtended n m e he =>
    refine os_of_straight_corr rfl _ ?_ rfl (corr_qStore_extended F ctx env d n m fl e he true)
    assign_tac

/-- A successful virtual Q address computation exposes exactly an operand-checker form. -/
theorem qMemAddr_of_amodeAddr {sb : Nat} {am : AMode} {uses : List CV} {w : Arm.ArmState}
    {a : BitVec 64} (h : amodeAddr sb am 16 uses w = some a) : QMemAddr am := by
  unfold amodeAddr at h
  split at h
  · exact .reg _ _
  · exact .scaled _ _
  · split at h
    · exact .scaledExtended _ _ _ (by assumption)
    · cases h
  · split at h
    · exact .extended _ _ _ (by assumption)
    · cases h
  · split at h
    · rename_i hbound
      exact .unscaled _ _ hbound.1 (by have := hbound.2; omega)
    · cases h
  · split at h
    · rename_i hbound
      exact .unsigned _ _ hbound.1 (by have := hbound.2; omega)
    · cases h
  · exact .slot _
  · exact .sp _
  · exact .fp _
  · cases h

end Backend.Proof
