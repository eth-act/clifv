import FV.Backend.Proof.NativeQContext
import FV.E2E.GuardedFP
import FV.Backend.Proof.IselVecMemArm
import FV.Backend.Proof.IselVecMemPayload
import FV.Backend.Proof.IselVecMemRules
import FV.Backend.Proof.RegallocVecMem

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

/-- A checked scaled-immediate virtual Q load refines the 16-byte read on the canonical run. -/
theorem straight_qLoad_unsigned (F : BitVec 64 → Prop) (ctx : FnCtx) (d base off : Nat)
    (fl : Clif.MemFlags) (b : CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase (.unsignedOffset (.vreg base .int) off) 16 [b] w = some a)
    (hav : Avoids F 16 a) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float)
      (.unsignedOffset (.vreg base .int) off) fl) [b] w =
      some ([Arm.read_mem_bytes 16 a w], w', .next) ∧ SameWorld F w' w := by
  change (if off % 16 = 0 ∧ off ≤ 4095 * 16 then
    some (lo64 b + BitVec.ofNat 64 off) else none) = some a at ha
  split at ha
  · rename_i h
    cases ha
    refine ss_qLoad (am := .unsignedOffset (.x 1) off) rfl rfl (by mr_fin)
      (by mr_fin) herr (by mr_fin) hav ?_
    dsimp only
    rw [execMInst_qload_unsigned _ _ (rd := 0) (rn := 1) (by decide) (by decide)
      h.1 (by have := h.2; omega)]
    mr_simp
    simp [Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.write_sfp, Arm.r_of_w_same]
  · cases ha

/-- A checked scaled-immediate virtual Q store writes the full placed value on the canonical run. -/
theorem straight_qStore_unsigned (F : BitVec 64 → Prop) (ctx : FnCtx) (d base off : Nat)
    (fl : Clif.MemFlags) (v b : CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase (.unsignedOffset (.vreg base .int) off) 16 [b] w = some a)
    (hav : Avoids F 16 a) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float)
      (.unsignedOffset (.vreg base .int) off) fl) [v, b] w =
      some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  change (if off % 16 = 0 ∧ off ≤ 4095 * 16 then
    some (lo64 b + BitVec.ofNat 64 off) else none) = some a at ha
  split at ha
  · rename_i h
    cases ha
    refine ss_qStore (am := .unsignedOffset (.x 1) off) rfl rfl (by mr_fin)
      (by mr_fin) (by simp [regVal]; mr_simp) herr (by mr_fin) hav ?_
    dsimp only
    rw [execMInst_qstore_unsigned _ _ (rd := 0) (rn := 1) (by decide) (by decide)
      h.1 (by have := h.2; omega)]
    mr_simp
    simp [Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.read_sfp, regVal, rnum, Arm.r_of_w_same]
  · cases ha

/-- A checked signed-immediate virtual Q load refines the canonical 16-byte read. -/
theorem straight_qLoad_unscaled (F : BitVec 64 → Prop) (ctx : FnCtx) (d base : Nat)
    (off : Int) (fl : Clif.MemFlags) (b : CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase (.unscaled (.vreg base .int) off) 16 [b] w = some a)
    (hav : Avoids F 16 a) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float)
      (.unscaled (.vreg base .int) off) fl) [b] w =
      some ([Arm.read_mem_bytes 16 a w], w', .next) ∧ SameWorld F w' w := by
  change (if -256 ≤ off ∧ off ≤ 255 then
    some (lo64 b + BitVec.ofInt 64 off) else none) = some a at ha
  split at ha
  · rename_i h
    cases ha
    refine ss_qLoad (am := .unscaled (.x 1) off) rfl rfl (by mr_fin)
      (by mr_fin) herr (by mr_fin) hav ?_
    dsimp only
    rw [execMInst_qload_unscaled _ _ (rd := 0) (rn := 1) (by decide) (by decide)
      h.1 (by have := h.2; omega)]
    mr_simp
    simp [Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.write_sfp, Arm.r_of_w_same]
  · cases ha

/-- A checked signed-immediate virtual Q store refines the canonical 16-byte write. -/
theorem straight_qStore_unscaled (F : BitVec 64 → Prop) (ctx : FnCtx) (d base : Nat)
    (off : Int) (fl : Clif.MemFlags) (v b : CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase (.unscaled (.vreg base .int) off) 16 [b] w = some a)
    (hav : Avoids F 16 a) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float)
      (.unscaled (.vreg base .int) off) fl) [v, b] w =
      some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  change (if -256 ≤ off ∧ off ≤ 255 then
    some (lo64 b + BitVec.ofInt 64 off) else none) = some a at ha
  split at ha
  · rename_i h
    cases ha
    refine ss_qStore (am := .unscaled (.x 1) off) rfl rfl (by mr_fin)
      (by mr_fin) (by simp [regVal]; mr_simp) herr (by mr_fin) hav ?_
    dsimp only
    rw [execMInst_qstore_unscaled _ _ (rd := 0) (rn := 1) (by decide) (by decide)
      h.1 (by have := h.2; omega)]
    mr_simp
    simp [Arm.read_gpr, Arm.read_pc, Arm.write_pc, Arm.read_sfp, regVal, rnum, Arm.r_of_w_same]
  · cases ha

/-- Canonical allocation maps the scaled index to x2 and retains the full Q load result. -/
theorem straight_qLoad_scaled (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (fl : Clif.MemFlags) (b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + (lo64 j <<< 4))) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float)
      (.regScaled (.vreg base .int) (.vreg idx .int)) fl) [b, j] w =
      some ([Arm.read_mem_bytes 16 (lo64 b + (lo64 j <<< 4)) w], w', .next) ∧
      SameWorld F w' w := by
  refine ss_qLoad (am := .regScaled (.x 1) (.x 2)) rfl rfl (by mr_fin)
    (by mr_fin) herr (by mr_simp; rfl) hav ?_
  dsimp only
  rw [execMInst_qload_scaled _ _ (rd := 0) (rn := 1) (rm := 2) (by decide) (by decide) (by decide)]
  mr_simp
  simp [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc,
    Arm.write_sfp, Arm.r_of_w_same, Arm.decode_reg_extend, uxtx_shift]

/-- Canonical allocation retains the entire Q store payload at the scaled index. -/
theorem straight_qStore_scaled (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (fl : Clif.MemFlags) (v b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + (lo64 j <<< 4))) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float)
      (.regScaled (.vreg base .int) (.vreg idx .int)) fl) [v, b, j] w =
      some ([], w', .next) ∧
      SameWorld F w' (Arm.write_mem_bytes 16 (lo64 b + (lo64 j <<< 4)) v w) := by
  refine ss_qStore (am := .regScaled (.x 1) (.x 2)) rfl rfl (by mr_fin)
    (by mr_fin) (by simp [regVal]; mr_simp) herr (by mr_simp; rfl) hav ?_
  dsimp only
  rw [execMInst_qstore_scaled _ _ (rd := 0) (rn := 1) (rm := 2) (by decide) (by decide) (by decide)]
  mr_simp
  simp [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc,
    Arm.read_sfp, regVal, rnum, Arm.r_of_w_same, Arm.decode_reg_extend, uxtx_shift]

/-- Canonical Q loading uses the unscaled GPR index as a byte displacement. -/
theorem straight_qLoad_reg (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (fl : Clif.MemFlags) (b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + lo64 j)) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float)
      (.regReg (.vreg base .int) (.vreg idx .int)) fl) [b, j] w =
      some ([Arm.read_mem_bytes 16 (lo64 b + lo64 j) w], w', .next) ∧ SameWorld F w' w := by
  refine ss_qLoad (am := .regReg (.x 1) (.x 2)) rfl rfl (by mr_fin)
    (by mr_fin) herr (by mr_fin) hav ?_
  dsimp only
  rw [execMInst_qload_reg _ _ (rd := 0) (rn := 1) (rm := 2) (by decide) (by decide) (by decide)]
  mr_simp
  simp [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc,
    Arm.write_sfp, Arm.r_of_w_same, Arm.decode_reg_extend, uxtx_shift]

/-- Canonical Q storing at an unscaled GPR index writes all sixteen bytes. -/
theorem straight_qStore_reg (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (fl : Clif.MemFlags) (v b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + lo64 j)) (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float)
      (.regReg (.vreg base .int) (.vreg idx .int)) fl) [v, b, j] w =
      some ([], w', .next) ∧
      SameWorld F w' (Arm.write_mem_bytes 16 (lo64 b + lo64 j) v w) := by
  refine ss_qStore (am := .regReg (.x 1) (.x 2)) rfl rfl (by mr_fin)
    (by mr_fin) (by simp [regVal]; mr_simp) herr (by mr_fin) hav ?_
  dsimp only
  rw [execMInst_qstore_reg _ _ (rd := 0) (rn := 1) (rm := 2) (by decide) (by decide) (by decide)]
  mr_simp
  simp [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr, Arm.read_pc, Arm.write_pc,
    Arm.read_sfp, regVal, rnum, Arm.r_of_w_same, Arm.decode_reg_extend, uxtx_shift]

/-- The canonical extended-index Q load agrees with the guarded virtual address computation. -/
theorem straight_qLoad_extended (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (e : ExtendOp) (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool)
    (fl : Clif.MemFlags) (b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + (extendVal e 64 j <<< (if scaled then 4 else 0 : Nat))))
    (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float)
      (if scaled then .regScaledExtended (.vreg base .int) (.vreg idx .int) e
       else .regExtended (.vreg base .int) (.vreg idx .int) e) fl) [b, j] w =
      some ([Arm.read_mem_bytes 16
        (lo64 b + (extendVal e 64 j <<< (if scaled then 4 else 0 : Nat))) w], w', .next) ∧
      SameWorld F w' w := by
  rcases he with rfl | rfl <;> cases scaled <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    refine ss_qLoad rfl rfl (by mr_fin) (by mr_fin) herr (by mr_simp <;> rfl) hav ?_
    mr_simp
    have hex (op : ExtendOp) (h : op = .uxtw ∨ op = .sxtw) (sh : Bool) (s : Arm.ArmState) :=
      execMInst_qload_extended ctx env0 (rd := 0) (rn := 1) (rm := 2)
        (by decide) (by decide) (by decide) op h sh fl s
    have huf := hex .uxtw (by decide) false
    have hut := hex .uxtw (by decide) true
    have hsf := hex .sxtw (by decide) false
    have hst := hex .sxtw (by decide) true
    simp only [Bool.false_eq_true, ite_false, ite_true] at huf hut hsf hst
    first | rw [huf] | rw [hut] | rw [hsf] | rw [hst]
    simp (config := {decide := true}) only [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr,
      Arm.read_pc, Arm.write_pc, Arm.write_sfp, Arm.r_of_w_same, Arm.r_of_w_different, rnum]
    simp [ext_uxtw _ (by decide : 0 ≤ 32), ext_uxtw _ (by decide : 4 ≤ 32),
      ext_sxtw _ (by decide : 0 ≤ 32), ext_sxtw _ (by decide : 4 ≤ 32), lo64]

/-- The canonical extended-index Q store agrees with the guarded virtual address computation. -/
theorem straight_qStore_extended (F : BitVec 64 → Prop) (ctx : FnCtx) (d base idx : Nat)
    (e : ExtendOp) (he : e = .uxtw ∨ e = .sxtw) (scaled : Bool)
    (fl : Clif.MemFlags) (v b j : CV) (w : Arm.ArmState)
    (hav : Avoids F 16 (lo64 b + (extendVal e 64 j <<< (if scaled then 4 else 0 : Nat))))
    (herr : Arm.r .ERR w = .None) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float)
      (if scaled then .regScaledExtended (.vreg base .int) (.vreg idx .int) e
       else .regExtended (.vreg base .int) (.vreg idx .int) e) fl) [v, b, j] w =
      some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16
        (lo64 b + (extendVal e 64 j <<< (if scaled then 4 else 0 : Nat))) v w) := by
  rcases he with rfl | rfl <;> cases scaled <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals
    refine ss_qStore rfl rfl (by mr_fin) (by mr_fin) (by simp [regVal]; mr_simp) herr (by mr_simp <;> rfl) hav ?_
    mr_simp
    have hex (op : ExtendOp) (h : op = .uxtw ∨ op = .sxtw) (sh : Bool) (s : Arm.ArmState) :=
      execMInst_qstore_extended ctx env0 (rd := 0) (rn := 1) (rm := 2)
        (by decide) (by decide) (by decide) op h sh fl s
    have huf := hex .uxtw (by decide) false
    have hut := hex .uxtw (by decide) true
    have hsf := hex .sxtw (by decide) false
    have hst := hex .sxtw (by decide) true
    simp only [Bool.false_eq_true, ite_false, ite_true] at huf hut hsf hst
    first | rw [huf] | rw [hut] | rw [hsf] | rw [hst]
    simp (config := {decide := true}) only [Arm.LDST.Reg_offset.value, Arm.read_gpr_zr, Arm.read_gpr,
      Arm.read_pc, Arm.write_pc, Arm.read_sfp, regVal, Arm.r_of_w_same, Arm.r_of_w_different, rnum]
    simp [ext_uxtw _ (by decide : 0 ≤ 32), ext_uxtw _ (by decide : 4 ≤ 32),
      ext_sxtw _ (by decide : 0 ≤ 32), ext_sxtw _ (by decide : 4 ≤ 32), lo64]

/-- The canonical execution of a frame-relative Q load may use x16, but only the Q
destination and masked scratch state change. -/
theorem ss_qLoad_frame {F : BitVec 64 → Prop} {ctx : FnCtx} {i : MInst} {uses : List CV}
    {w : Arm.ArmState} {ops : Array Operand} {fl : Clif.MemFlags} {am : AMode}
    {a : BitVec 64} (hops : i.operands = .ok ops)
    (hic : i.assign (canonRegs ops) = .ok (.load .fpuLoad128 (.v 0) am fl))
    (hdv : ∀ s, defVals ops (canonRegs ops) s = [regVal s (.v 0)])
    (hsw : SameWorld F (placeUses ops (canonRegs ops) uses w) w)
    (herr : Arm.r .ERR w = .None) (hal : Arm.CheckSPAlignment w)
    (ha : am.addr ctx 16 (placeUses ops (canonRegs ops) uses w) = a) (hav : Avoids F 16 a)
    (b : Reg) (hb : b = .sp ∨ b = .x 29) (off : Int)
    (haddr : ∀ s, am.addr ctx 16 s = regX s b + BitVec.ofInt 64 off)
    (hf : memFinalize ctx am 16 = memFinalize ctx (.regOffset b off) 16) :
    ∃ w', straightSem F ctx i uses w = some ([Arm.read_mem_bytes 16 a w], w', .next) ∧
      SameWorld F w' w := by
  generalize ht : placeUses ops (canonRegs ops) uses w = t at hsw ha
  have hal' : Arm.CheckSPAlignment t :=
    align_of_spEq (sw_r_eq hsw (f := .GPR 31#5) (by simp [Masked])).symm hal
  obtain ⟨pc, o, hex⟩ := execMInst_qload_frame ctx env0 b hb am off (rd := 0) (by decide) fl t hal' hf
  rw [← haddr, ha] at hex
  have hread : Arm.read_mem_bytes 16 a t = Arm.read_mem_bytes 16 a w := by
    simpa [ldV, ScalarSize.bytes] using ldV_congr .size128 hsw.2.1 hav
  let u := Arm.w .PC pc (Arm.w (.SFP 0#5) (Arm.read_mem_bytes 16 a t) (x16w o t))
  have hsame : SameWorld F u w := SameWorld.w_left (by simp [Masked])
    (SameWorld.w_left (by simp [Masked]) (sameWorld_x16w o none hsw))
  refine ⟨u, ?_, hsame⟩
  have haccess : ∀ p ∈ (MInst.load .fpuLoad128 (.v 0) am fl).accesses ctx
      (placeUses ops (canonRegs ops) uses w), Avoids F p.2 p.1 := by
    rw [ht]
    intro p hp
    simp [MInst.accesses] at hp
    subst p
    change Avoids F 16 (am.addr ctx 16 t)
    rwa [ha]
  have hex' : execMInst ctx env0 (.load .fpuLoad128 (.v 0) am fl)
      (placeUses ops (canonRegs ops) uses w) = some u := by
    rw [ht]
    exact hex
  rw [straightSem_of hops hic haccess hex' ?_ ?_, hdv]
  · simp [u, regVal, rnum, hread]
  · rw [← herr]; exact hsame.1 .ERR (by simp [Masked])
  · exact hsame.2.2

/-- The canonical frame Q store writes all sixteen bytes and masks the optional scratch update. -/
theorem ss_qStore_frame {F : BitVec 64 → Prop} {ctx : FnCtx} {i : MInst} {uses : List CV}
    {w : Arm.ArmState} {ops : Array Operand} {fl : Clif.MemFlags} {am : AMode}
    {a : BitVec 64} {v : CV} (hops : i.operands = .ok ops)
    (hic : i.assign (canonRegs ops) = .ok (.store .fpuStore128 (.v 0) am fl))
    (hdv : ∀ s, defVals ops (canonRegs ops) s = [])
    (hsw : SameWorld F (placeUses ops (canonRegs ops) uses w) w)
    (hv : regVal (placeUses ops (canonRegs ops) uses w) (.v 0) = v)
    (herr : Arm.r .ERR w = .None) (hal : Arm.CheckSPAlignment w)
    (ha : am.addr ctx 16 (placeUses ops (canonRegs ops) uses w) = a) (hav : Avoids F 16 a)
    (b : Reg) (hb : b = .sp ∨ b = .x 29) (off : Int)
    (haddr : ∀ s, am.addr ctx 16 s = regX s b + BitVec.ofInt 64 off)
    (hf : memFinalize ctx am 16 = memFinalize ctx (.regOffset b off) 16) :
    ∃ w', straightSem F ctx i uses w = some ([], w', .next) ∧
      SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  generalize ht : placeUses ops (canonRegs ops) uses w = t at hsw hv ha
  have hal' : Arm.CheckSPAlignment t :=
    align_of_spEq (sw_r_eq hsw (f := .GPR 31#5) (by simp [Masked])).symm hal
  obtain ⟨pc, o, hex⟩ := execMInst_qstore_frame ctx env0 b hb am off (rd := 0) (by decide) fl t hal' hf
  have hv' : Arm.read_sfp 128 (rnum 0) t = v := hv
  rw [← haddr, ha, hv'] at hex
  let u := Arm.w .PC pc (Arm.write_mem_bytes 16 a v (x16w o t))
  have hsame : SameWorld F u (Arm.write_mem_bytes 16 a v w) :=
    SameWorld.w_left (by simp [Masked])
      (SameWorld.write_mem_bytes (sameWorld_x16w o none hsw) _ _ _)
  refine ⟨u, ?_, hsame⟩
  have haccess : ∀ p ∈ (MInst.store .fpuStore128 (.v 0) am fl).accesses ctx
      (placeUses ops (canonRegs ops) uses w), Avoids F p.2 p.1 := by
    rw [ht]
    intro p hp
    simp [MInst.accesses] at hp
    subst p
    change Avoids F 16 (am.addr ctx 16 t)
    rwa [ha]
  have hex' : execMInst ctx env0 (.store .fpuStore128 (.v 0) am fl)
      (placeUses ops (canonRegs ops) uses w) = some u := by
    rw [ht]
    exact hex
  rw [straightSem_of hops hic haccess hex' ?_ ?_, hdv]
  · rw [hsame.1 .ERR (by simp [Masked]), Arm.r_of_write_mem_bytes, herr]
  · rw [hsame.2.2, Arm.write_mem_bytes_program]

set_option maxHeartbeats 1000000 in
/-- A Q load through any source-admitted address has the canonical 16-byte read effect. -/
theorem straight_qLoad (F : BitVec 64 → Prop) (ctx : FnCtx) (d : Nat) (am : AMode)
    (fl : Clif.MemFlags) (us : List CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase am 16 us w = some a) (hav : Avoids F 16 a)
    (herr : Arm.r .ERR w = .None) (hal : Arm.CheckSPAlignment w) :
    ∃ w', straightSem F ctx (.load .fpuLoad128 (.vreg d .float) am fl) us w =
      some ([Arm.read_mem_bytes 16 a w], w', .next) ∧ SameWorld F w' w := by
  have ha' := ha
  unfold amodeAddr at ha
  split at ha
  · cases ha
    exact straight_qLoad_reg F ctx _ _ _ fl _ _ w hav herr
  · cases ha
    exact straight_qLoad_scaled F ctx _ _ _ fl _ _ w hav herr
  · split at ha
    · rename_i he
      cases ha
      exact straight_qLoad_extended F ctx _ _ _ _ he true fl _ _ w hav herr
    · cases ha
  · split at ha
    · rename_i e b j he
      cases ha
      simpa only [Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero] using
        straight_qLoad_extended F ctx d _ _ e he false fl b j w
          (by simpa only [Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero] using hav) herr
    · cases ha
  · exact straight_qLoad_unscaled F ctx _ _ _ fl _ w a ha' hav herr
  · exact straight_qLoad_unsigned F ctx _ _ _ fl _ w a ha' hav herr
  · cases ha
    rename_i off
    exact ss_qLoad_frame (am := .slotOffset off) rfl rfl (by mr_fin) (by mr_fin)
      herr hal (by mr_fin) hav .sp (.inl rfl) (off + ctx.slotBase) (fun _ => rfl) rfl
  · cases ha
    rename_i off
    exact ss_qLoad_frame (am := .spOffset off) rfl rfl (by mr_fin) (by mr_fin)
      herr hal (by mr_fin) hav .sp (.inl rfl) off (fun _ => rfl) rfl
  · cases ha
    rename_i off
    exact ss_qLoad_frame (am := .fpOffset off) rfl rfl (by mr_fin) (by mr_fin)
      herr hal (by mr_fin) hav (.x 29) (.inr rfl) off (fun _ => rfl) rfl
  · cases ha

set_option maxHeartbeats 1000000 in
/-- A Q store through any source-admitted address has the canonical 16-byte write effect. -/
theorem straight_qStore (F : BitVec 64 → Prop) (ctx : FnCtx) (d : Nat) (am : AMode)
    (fl : Clif.MemFlags) (v : CV) (us : List CV) (w : Arm.ArmState) (a : BitVec 64)
    (ha : amodeAddr ctx.slotBase am 16 us w = some a) (hav : Avoids F 16 a)
    (herr : Arm.r .ERR w = .None) (hal : Arm.CheckSPAlignment w) :
    ∃ w', straightSem F ctx (.store .fpuStore128 (.vreg d .float) am fl) (v :: us) w =
      some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  have ha' := ha
  unfold amodeAddr at ha
  split at ha
  · cases ha
    exact straight_qStore_reg F ctx _ _ _ fl v _ _ w hav herr
  · cases ha
    exact straight_qStore_scaled F ctx _ _ _ fl v _ _ w hav herr
  · split at ha
    · rename_i he
      cases ha
      exact straight_qStore_extended F ctx _ _ _ _ he true fl v _ _ w hav herr
    · cases ha
  · split at ha
    · rename_i e b j he
      cases ha
      simpa only [Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero] using
        straight_qStore_extended F ctx d _ _ e he false fl v b j w
          (by simpa only [Bool.false_eq_true, ite_false, BitVec.shiftLeft_zero] using hav) herr
    · cases ha
  · exact straight_qStore_unscaled F ctx _ _ _ fl v _ w a ha' hav herr
  · exact straight_qStore_unsigned F ctx _ _ _ fl v _ w a ha' hav herr
  · cases ha
    rename_i off
    exact ss_qStore_frame (am := .slotOffset off) rfl rfl (by mr_fin) (by mr_fin)
      (by simp [regVal]; mr_simp) herr hal (by mr_fin) hav .sp (.inl rfl) (off + ctx.slotBase) (fun _ => rfl) rfl
  · cases ha
    rename_i off
    exact ss_qStore_frame (am := .spOffset off) rfl rfl (by mr_fin) (by mr_fin)
      (by simp [regVal]; mr_simp) herr hal (by mr_fin) hav .sp (.inl rfl) off (fun _ => rfl) rfl
  · cases ha
    rename_i off
    exact ss_qStore_frame (am := .fpOffset off) rfl rfl (by mr_fin) (by mr_fin)
      (by simp [regVal]; mr_simp) herr hal (by mr_fin) hav (.x 29) (.inr rfl) off (fun _ => rfl) rfl
  · cases ha

end Backend.Proof

namespace E2E

open Backend Backend.Proof

open Classical in
/-- Extend guarded semantics with native Q transfers. Address failure or a read into the
masked region makes the access undefined; scalar instructions use the original semantics. -/
noncomputable def withQMem (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem) : Sem :=
  fun i us w =>
    match i, us with
    | .load .fpuLoad128 (.vreg _ .float) am _, _ =>
      match amodeAddr ctx.slotBase am 16 us w with
      | none => none
      | some a =>
        if Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k)) then
          if Arm.r .ERR w = .None ∧ Arm.CheckSPAlignment w then straightSem F ctx i us w
          else some ([Arm.read_mem_bytes 16 a w], w, .next)
        else none
    | .store .fpuStore128 (.vreg _ .float) am _, v :: args =>
      match amodeAddr ctx.slotBase am 16 args w with
      | none => none
      | some a =>
        if Avoids F 16 a then
          if Arm.r .ERR w = .None ∧ Arm.CheckSPAlignment w then straightSem F ctx i us w
          else some ([], Arm.write_mem_bytes 16 a v w, .next)
        else none
    | .store .fpuStore128 (.vreg _ .float) _ _, [] => none
    | _, _ => base i us w

theorem withQMem_load (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem)
    (d : Nat) (am : AMode) (fl : Clif.MemFlags) (us : List CV) (w : Arm.ArmState)
    (a : BitVec 64) (ha : amodeAddr ctx.slotBase am 16 us w = some a) (hav : Avoids F 16 a)
    (hrd : ∀ k < 16, Rd (a + BitVec.ofNat 64 k)) :
    ∃ w', withQMem F Rd ctx base (.load .fpuLoad128 (.vreg d .float) am fl) us w =
      some ([Arm.read_mem_bytes 16 a w], w', .next) ∧ SameWorld F w' w := by
  have hg : Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k)) := ⟨hav, hrd⟩
  simp only [withQMem, ha, ite_eq_left hg]
  split
  · rename_i h
    exact straight_qLoad F ctx d am fl us w a ha hav h.1 h.2
  · exact ⟨w, rfl, SameWorld.refl F w⟩

theorem withQMem_store (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem)
    (d : Nat) (am : AMode) (fl : Clif.MemFlags) (v : CV) (us : List CV) (w : Arm.ArmState)
    (a : BitVec 64) (ha : amodeAddr ctx.slotBase am 16 us w = some a) (hav : Avoids F 16 a) :
    ∃ w', withQMem F Rd ctx base (.store .fpuStore128 (.vreg d .float) am fl) (v :: us) w =
      some ([], w', .next) ∧ SameWorld F w' (Arm.write_mem_bytes 16 a v w) := by
  simp only [withQMem, ha, ite_eq_left hav]
  split
  · rename_i h
    exact straight_qStore F ctx d am fl v us w a ha hav h.1 h.2
  · exact ⟨_, rfl, SameWorld.refl F _⟩

/-- Guarded Q execution discharges both source-lowering memory contracts at the actual slot base. -/
theorem withQMem_refines (F Rd : BitVec 64 → Prop) (ctx : FnCtx) (base : Sem) :
    QLoadRefines Rd F ctx.slotBase (withQMem F Rd ctx base) ∧
      QStoreRefines F ctx.slotBase (withQMem F Rd ctx base) :=
  ⟨withQMem_load F Rd ctx base, withQMem_store F Rd ctx base⟩

/-- Native Q loads reading outside `Z` agree across worlds that agree outside `Z`. -/
theorem withQMem_load_lockstep {F Z : BitVec 64 → Prop} (hFZ : ∀ a, F a → Z a)
    (ctx : FnCtx) (base : Sem) (d : Nat) (am : AMode) (fl : Clif.MemFlags)
    (us : List CV) {w w' : Arm.ArmState} (hw : SameWorld Z w w')
    {o o' : List CV} {s s' : Arm.ArmState} {c c' : Backend.Proof.Ctl}
    (h : withQMem F (fun a => ¬ Z a) ctx base (.load .fpuLoad128 (.vreg d .float) am fl) us w =
      some (o, s, c))
    (h' : withQMem F (fun a => ¬ Z a) ctx base (.load .fpuLoad128 (.vreg d .float) am fl) us w' =
      some (o', s', c')) :
    o = o' ∧ c = c' ∧ SameWorld Z s s' := by
  cases ha : amodeAddr ctx.slotBase am 16 us w with
  | none => simp [withQMem, ha] at h
  | some a =>
    by_cases hg : Avoids F 16 a ∧ (∀ k < 16, ¬ Z (a + BitVec.ofNat 64 k))
    · have ha' := (amodeAddr_sameWorld hw ctx.slotBase am 16 us).symm.trans ha
      obtain ⟨t, ht, hwt⟩ := withQMem_load F (fun a => ¬ Z a) ctx base d am fl us w a ha hg.1 hg.2
      obtain ⟨t', ht', hwt'⟩ := withQMem_load F (fun a => ¬ Z a) ctx base d am fl us w' a ha' hg.1 hg.2
      rw [ht] at h
      rw [ht'] at h'
      cases h
      cases h'
      refine ⟨?_, rfl, (SameWorld.mono hFZ hwt).trans (hw.trans (SameWorld.mono hFZ hwt').symm)⟩
      rw [read_mem_bytes_sameWorld hw hg.2]
    · simp [withQMem, ha, hg] at h

/-- Native Q stores in lockstep update identical bytes and preserve agreement outside `Z`. -/
theorem withQMem_store_lockstep {F Z : BitVec 64 → Prop} (hFZ : ∀ a, F a → Z a)
    (ctx : FnCtx) (base : Sem) (d : Nat) (am : AMode) (fl : Clif.MemFlags)
    (v : CV) (us : List CV) {w w' : Arm.ArmState} (hw : SameWorld Z w w')
    {o o' : List CV} {s s' : Arm.ArmState} {c c' : Backend.Proof.Ctl}
    (h : withQMem F (fun a => ¬ Z a) ctx base (.store .fpuStore128 (.vreg d .float) am fl)
      (v :: us) w = some (o, s, c))
    (h' : withQMem F (fun a => ¬ Z a) ctx base (.store .fpuStore128 (.vreg d .float) am fl)
      (v :: us) w' = some (o', s', c')) :
    o = o' ∧ c = c' ∧ SameWorld Z s s' := by
  cases ha : amodeAddr ctx.slotBase am 16 us w with
  | none => simp [withQMem, ha] at h
  | some a =>
    by_cases hg : Avoids F 16 a
    · have ha' := (amodeAddr_sameWorld hw ctx.slotBase am 16 us).symm.trans ha
      obtain ⟨t, ht, hwt⟩ := withQMem_store F (fun a => ¬ Z a) ctx base d am fl v us w a ha hg
      obtain ⟨t', ht', hwt'⟩ := withQMem_store F (fun a => ¬ Z a) ctx base d am fl v us w' a ha' hg
      rw [ht] at h
      rw [ht'] at h'
      cases h
      cases h'
      exact ⟨rfl, rfl, (SameWorld.mono hFZ hwt).trans
        ((SameWorld.write_mem_bytes hw _ _ _).trans (SameWorld.mono hFZ hwt').symm)⟩
    · simp [withQMem, ha, hg] at h

/-- Guarded Q memory respects the same alias and control-flow rewrites as the
scalar driver. Renaming cannot change the computed address or read guard. -/
theorem withQMem_driver {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hb : Driver.DriverSem base) : Driver.DriverSem (withQMem F Rd ctx base) := by
  refine ⟨⟨hb.jump, ?_, ?_⟩, hb.args⟩
  · intro g gn hg i
    have hbase := hb.rename g gn hg i
    have hx : ∀ n, g (.x n) = .x n := fun n => hg.real _ (by simp)
    have hv : ∀ n, g (.v n) = .v n := fun n => hg.real _ (by simp)
    have hz : g .xzr = .xzr := hg.real _ (by simp)
    have hp : g .sp = .sp := hg.real _ (by simp)
    cases i <;> try exact hbase
    case load op r am fl =>
      cases op <;> try exact hbase
      cases r <;> simp only [MInst.mapRegs, hg.vreg, hx, hv, hz, hp] at hbase ⊢ <;> try exact hbase
      case vreg d c =>
        cases c <;> try exact hbase
        funext us w
        simp only [withQMem, amodeAddr_mapRegs hg]
        have he := congrFun (congrFun (straightSem_mapRegs (F := F) (ctx := ctx) hg
          (.load .fpuLoad128 (.vreg d .float) am fl)) us) w
        simp only [MInst.mapRegs, hg.vreg] at he
        rw [he]
    case store op r am fl =>
      cases op <;> try exact hbase
      cases r <;> simp only [MInst.mapRegs, hg.vreg, hx, hv, hz, hp] at hbase ⊢ <;> try exact hbase
      case vreg d c =>
        cases c <;> try exact hbase
        funext us w
        cases us with
        | nil => rfl
        | cons v rest =>
          simp only [withQMem, amodeAddr_mapRegs hg]
          have he := congrFun (congrFun (straightSem_mapRegs (F := F) (ctx := ctx) hg
            (.store .fpuStore128 (.vreg d .float) am fl)) (v :: rest)) w
          simp only [MInst.mapRegs, hg.vreg] at he
          rw [he]
  · intro i ls i' h
    rcases setTargets_cases h with ⟨_, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl, rfl, _⟩ | ⟨_, _, _, rfl, rfl, _, _⟩
    all_goals exact hb.retarget _ _ _ h

/-- Adding Q transfers does not change the semantics of any instruction covered by `ispec`. -/
theorem withQMem_refines_base {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (hb : Refines F base) : Refines F (withQMem F Rd ctx base) := by
  intro i us w outs w' ctl h
  unfold withQMem
  split
  · cases us <;> simp [ispec, ispecFP] at h
  · simp [ispec, ispecFP] at h
  · simp [ispec, ispecFP] at h
  · exact hb i us w outs w' h

/-- Adding full-width Q transfers leaves integer and scalar FP entry loads
unchanged, so one entry sequence can use both kinds of argument load. -/
theorem withQMem_intLoad {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (op : LoadOp) (d : Nat) (am : AMode) (fl : Clif.MemFlags)
    (us : List CV) (w : Arm.ArmState) :
    withQMem F Rd ctx base (.load op (.vreg d .int) am fl) us w =
      base (.load op (.vreg d .int) am fl) us w := by
  cases op <;> rfl

theorem withQMem_scalarLoad {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (sz : ScalarSize) (d : Nat) (am : AMode) (fl : Clif.MemFlags)
    (us : List CV) (w : Arm.ArmState) :
    withQMem F Rd ctx base (.fpuLoad sz (.vreg d .float) am fl) us w =
      base (.fpuLoad sz (.vreg d .float) am fl) us w := rfl

/-- The scalar memory contracts remain available in the same execution model
as Q loads and stores. -/
theorem withQMem_memRefines {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (h : MemRefines F ctx.slotBase syms base) :
    MemRefines F ctx.slotBase syms (withQMem F Rd ctx base) := by
  obtain ⟨hload, hstore, ha, hg, har, hrel, hrmw, hcas, htls⟩ := h
  refine ⟨?_, ?_, ha, hg, har, hrel, hrmw, hcas, htls⟩
  · intro op d am fl us w a hop haddr hav
    simpa only [withQMem_intLoad] using hload op d am fl us w a hop haddr hav
  · intro op d am fl v us w a hop haddr hav
    cases op <;> exact hstore _ d am fl v us w a hop haddr hav

theorem withQMem_memRefinesFP {F Rd Rdf : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    (h : MemRefinesFP Rdf F ctx.slotBase base) :
    MemRefinesFP Rdf F ctx.slotBase (withQMem F Rd ctx base) := h

/-- Extend the existing guarded scalar semantics and compose the selected Q root through
the original CLIF memory instruction to the canonical Arm execution. -/
theorem qMemRootInst_guarded {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {X : ExtSem}
    {syms : String → Option Nat} {exts : List Clif.ExtFunc} {sigs : List Clif.Signature}
    {sp0 : BitVec 64} {Pc : String → Clif.Signature → List Clif.Val → Clif.Mem → Prop}
    {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function} {lctx : Ctx}
    (hMR : MRStable F MR) (hctx : CtxInvT f lctx true)
    (hMRo : MemRelOk F ctx.slotBase syms f MR)
    {r : Isle.Rule} {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : lctx.insts[ii]? = some info) (hic : info.clif = some inst)
    (hscope : QMemRootInst lctx r inst)
    {cfg : Isle.Config} (hco : cfg.checkOverlap = false)
    {m n : Nat} (hm : 1000 ≤ m) (hn : 1000 ≤ n)
    {st st' : LState} {tr tr' : Array Isle.RuleId} (hvb : ValsBelow lctx st)
    {env' : Isle.Interp.Env V} {s1 : LState × Array Isle.RuleId} {out : V}
    (hmatch : (Isle.Interp.matchRule Isle.Aarch64.program (Backend.sem lctx) cfg m r
      [.inst ii]).run (st, tr) = .ok (some env', s1))
    (heval : (Isle.Interp.evalExpr Isle.Aarch64.program (Backend.sem lctx) cfg n r.rhs
      env').run s1 = .ok (some out, (st', tr'))) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd (withQMem F Rd ctx (csemGF F ctx X Rd syms exts sigs sp0 Pc))
        MR env cp lctx inst info.results st rss st' ms := by
  let base := csemGF F ctx X Rd syms exts sigs sp0 Pc
  have hb : Refines F base := refines_csemGF
  obtain ⟨hL, hS⟩ := withQMem_refines F Rd ctx base
  exact qMemRootInst_ok (withQMem_refines_base hb) hMR hL hS hctx hMRo hi hic hscope
    hco hm hn hvb hmatch heval

/-- A checked context and the actual generated selector receipt supply
the source-to-VCode contract for a native vector load or store. -/
theorem qMemRun_guarded {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hb : Refines F base)
    {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function} {lctx : Ctx}
    (hMR : MRStable F MR) (hctx : nativeQCtxCheck f lctx = true)
    (hMRo : MemRelOk F ctx.slotBase syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : lctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {st st' : LState} {tr : List Isle.RuleId} {out : V}
    (hvb : ValsBelow lctx st) (hc : qMemTraceB lctx inst tr = true)
    (hrun : runTerm lctx "lower" [.inst ii] st = .ok (some out, st', tr)) :
    ∃ ms rss, st'.emitted = st.emitted ++ ms.toArray ∧ out = .regsVec rss ∧
      LowerInstOkR Rd (withQMem F Rd ctx base)
        MR env cp lctx inst info.results st rss st' ms := by
  obtain ⟨hL, hS⟩ := withQMem_refines F Rd ctx base
  exact qMemRun_ok (withQMem_refines_base hb) hMR hL hS (nativeQCtxCheck_sound hctx)
    hMRo hi hic hvb hc hrun

private def fragmentMatches (body code : Array MInst) (k : Nat) : Nat → Bool
  | 0 => true
  | i + 1 => decide (body[k + i]? = code[i]?) && fragmentMatches body code k i

private theorem fragmentMatches_at {body code : Array MInst} {k n : Nat}
    (h : fragmentMatches body code k n = true) {i : Nat} (hi : i < n) :
    body[k + i]? = code[i]? := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fragmentMatches, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases he : i = n
    · simpa [he] using h.1
    · exact ih h.2 (by omega)

/-- Tie a successful selector run to an exact contiguous range of emitted
VCode, leaving at least one instruction for the continuation. -/
def qMemFragmentB (vb : VBlock) (k : Nat) (code : Array MInst) : Bool :=
  decide (k + code.size < vb.insts.size) && fragmentMatches vb.insts code k code.size

theorem qMemFragmentB_sound {vb : VBlock} {k : Nat} {code : Array MInst}
    (h : qMemFragmentB vb k code = true) :
    Driver.SegAt vb k code.toList ∧ k + code.size < vb.insts.size := by
  simp only [qMemFragmentB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.1⟩
  intro i hi
  have hj : i < code.size := by simpa using hi
  simpa [Array.getElem?_eq_getElem hj] using fragmentMatches_at h.2 hj

/-- Finalizing a block with the driver's register map preserves its checked
statement offsets, including the bound on the continuation. -/
theorem qMemFragmentB_mapRegs {vb : VBlock} {k : Nat} {code : Array MInst}
    (h : qMemFragmentB vb k code = true) (g : Reg → Reg) :
    qMemFragmentB
      { vb with insts := vb.insts.map (MInst.mapRegs g), branchArgs := vb.branchArgs.map g }
      k (code.map (MInst.mapRegs g)) = true := by
  simp only [qMemFragmentB, Bool.and_eq_true, decide_eq_true_eq, Array.size_map] at h ⊢
  refine ⟨h.1, ?_⟩
  have hm : ∀ i < code.size,
      (vb.insts.map (MInst.mapRegs g))[k + i]? = (code.map (MInst.mapRegs g))[i]? := by
    intro i hi
    simp only [Array.getElem?_map, fragmentMatches_at h.2 hi]
  have aux : ∀ n ≤ code.size, fragmentMatches (vb.insts.map (MInst.mapRegs g))
      (code.map (MInst.mapRegs g)) k n = true := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      simp only [fragmentMatches, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hm n (by omega), ih (by omega)⟩
  exact aux _ (by omega)

/-- Execute a selected native memory statement at its actual block offset.
The fragment premise ties the selector's output to the VCode being run. -/
theorem qMemFragment_steps {Rd : BitVec 64 → Prop} {isem : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {inst : Clif.Inst} {results : List Nat} {st st' : LState} {rss : List (List Reg)}
    {ms : List MInst} (hinst : LowerInstOkR Rd isem MR env p lctx inst results st rss st' ms)
    (hemit : st'.emitted = st.emitted ++ ms.toArray) (hempty : st.emitted = #[])
    {vc : VCode} {b k : Nat} {vb : VBlock} (hvb : vc.blocks[b]? = some vb)
    (hcheck : qMemFragmentB vb k st'.emitted = true)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr ρ) (hd : DFGCons lctx fr)
    (hm : MR fr.slots cm w) (hr : InitIn Rd cm)
    {vals : List Clif.Val} {cm' : Clif.Mem}
    (hs : instOutcome env p fr cm inst = .ok (vals, cm')) :
    ∃ ρ' w', Star (VStep vc isem) (.run ⟨b, k, ρ, w⟩) (.run ⟨b, k + ms.length, ρ', w'⟩) ∧
      (results = [] ∨ ResultsHeld st.nextVreg fr rss vals ρ') ∧ MR fr.slots cm' w' := by
  have hrun := hinst.run fr cm ρ w hf hv hd hm hr
  rw [hs] at hrun
  obtain ⟨_, ρ', w', hseq, hval, hmem⟩ := hrun
  obtain ⟨hseg, hbody⟩ := qMemFragmentB_sound hcheck
  rw [hemit, hempty] at hseg hbody
  refine ⟨ρ', w', Driver.seqRun_fall_star hvb ?_ ?_ hseq, hval, hmem⟩
  · simpa using hseg
  · simpa using hbody

/-- Compose a checked selector run with execution at its certified block offset. -/
theorem qMemRun_steps {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {base : Sem}
    {syms : String → Option Nat} (hb : Refines F base)
    {MR : MemRelT} {env : Clif.Env} {cp : Clif.Program} {f : Clif.Function} {lctx : Ctx}
    (hMR : MRStable F MR) (hctx : nativeQCtxCheck f lctx = true)
    (hMRo : MemRelOk F ctx.slotBase syms f MR)
    {ii : Nat} {info : IInfo} {inst : Clif.Inst}
    (hi : lctx.insts[ii]? = some info) (hic : info.clif = some inst)
    {st st' : LState} {tr : List Isle.RuleId} {out : V}
    (hvb : ValsBelow lctx st) (hc : qMemTraceB lctx inst tr = true)
    (hrun : runTerm lctx "lower" [.inst ii] st = .ok (some out, st', tr))
    (hempty : st.emitted = #[]) {vc : VCode} {b k : Nat} {vb : VBlock}
    (hblock : vc.blocks[b]? = some vb) (hcheck : qMemFragmentB vb k st'.emitted = true)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr ρ) (hd : DFGCons lctx fr)
    (hm : MR fr.slots cm w) (hr : InitIn Rd cm)
    {vals : List Clif.Val} {cm' : Clif.Mem}
    (hs : instOutcome env cp fr cm inst = .ok (vals, cm')) :
    let isem := withQMem F Rd ctx base
    ∃ rss ρ' w', out = .regsVec rss ∧
      Star (VStep vc isem) (.run ⟨b, k, ρ, w⟩)
        (.run ⟨b, k + st'.emitted.size, ρ', w'⟩) ∧
      (info.results = [] ∨ ResultsHeld st.nextVreg fr rss vals ρ') ∧ MR fr.slots cm' w' := by
  obtain ⟨ms, rss, hemit, hout, hinst⟩ :=
    qMemRun_guarded (Rd := Rd) hb hMR hctx hMRo hi hic hvb hc hrun
  obtain ⟨ρ', w', hsteps, hres, hmem⟩ :=
    qMemFragment_steps hinst hemit hempty hblock hcheck hf hv hd hm hr hs
  exact ⟨rss, ρ', w', hout, by simpa [hemit, hempty] using hsteps, hres, hmem⟩

/-- Preserve the trap code when a selected statement has an explicit source
trap and its emitted fragment occupies the checked block offset. -/
theorem qMemFragment_trap {Rd : BitVec 64 → Prop} {isem : Sem}
    {MR : MemRelT} {env : Clif.Env} {p : Clif.Program} {lctx : Ctx}
    {inst : Clif.Inst} {results : List Nat} {st st' : LState} {rss : List (List Reg)}
    {ms : List MInst} (hinst : LowerInstOkR Rd isem MR env p lctx inst results st rss st' ms)
    (hemit : st'.emitted = st.emitted ++ ms.toArray) (hempty : st.emitted = #[])
    {vc : VCode} {b k : Nat} {vb : VBlock} (hvb : vc.blocks[b]? = some vb)
    (hseg : Driver.SegAt vb k st'.emitted.toList)
    {fr : Clif.Frame} {cm : Clif.Mem} {ρ : Nat → CV} {w : Arm.ArmState}
    (hf : fr.func = lctx.func) (hv : ValsHeld fr ρ) (hd : DFGCons lctx fr)
    (hm : MR fr.slots cm w) (hr : InitIn Rd cm) {c : Clif.TrapCode}
    (hs : instOutcome env p fr cm inst = .trap c) (hexp : explicitTrapInst inst = true) :
    Driver.VTrapFrom vc isem ⟨b, k, ρ, w⟩ c := by
  have hrun := hinst.run fr cm ρ w hf hv hd hm hr
  rw [hs] at hrun
  obtain ⟨_, j, i, ops, ρ₁, w₁, outs, w₂, hseq, hcode⟩ := hrun hexp
  rw [hemit, hempty] at hseg
  have hsegment : Driver.SegAt vb k ms := by simpa using hseg
  obtain ⟨hsteps, _, hi, hop, hsem, _, _⟩ := Driver.seqRun_stop_star hvb hsegment hseq
  exact ⟨b, k + j, ρ₁, w₁, vb, i, ops, outs, w₂, hsteps, hvb, hi, hop, hsem, hcode⟩

/-- Accepted operands for a guarded Q load execute under arbitrary checked allocation. -/
theorem os_withQMem_load {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {env : Env}
    {base : Sem} (d : Nat) (am : AMode) (fl : Clif.MemFlags) :
    OperandsSound F (execMInst ctx env) (withQMem F Rd ctx base)
      (.load .fpuLoad128 (.vreg d .float) am fl) := by
  intro c wh ops regs i' s w outs w' hops hst hasg hw hal herr hsem
  have hg : Arm.r .ERR w = .None ∧ Arm.CheckSPAlignment w :=
    ⟨(sw_r_eq hw (f := .ERR) (by simp [Masked])).trans herr,
      align_of_spEq (sw_r_eq hw (f := .GPR 31#5) (by simp [Masked])) hal⟩
  cases ha : amodeAddr ctx.slotBase am 16 (useVals ops regs s) w with
  | none => simp [withQMem, ha] at hsem
  | some a =>
    by_cases hr : Avoids F 16 a ∧ (∀ k < 16, Rd (a + BitVec.ofNat 64 k))
    · simp only [withQMem, ha, ite_eq_left hr, ite_eq_left hg] at hsem
      exact os_qLoad d fl (qMemAddr_of_amodeAddr ha)
        c wh ops regs i' s w outs w' hops hst hasg hw hal herr hsem
    · simp [withQMem, ha, hr] at hsem

/-- Accepted operands for a guarded Q store execute under arbitrary checked allocation. -/
theorem os_withQMem_store {F Rd : BitVec 64 → Prop} {ctx : FnCtx} {env : Env}
    {base : Sem} (d : Nat) (am : AMode) (fl : Clif.MemFlags) :
    OperandsSound F (execMInst ctx env) (withQMem F Rd ctx base)
      (.store .fpuStore128 (.vreg d .float) am fl) := by
  intro c wh ops regs i' s w outs w' hops hst hasg hw hal herr hsem
  have hg : Arm.r .ERR w = .None ∧ Arm.CheckSPAlignment w :=
    ⟨(sw_r_eq hw (f := .ERR) (by simp [Masked])).trans herr,
      align_of_spEq (sw_r_eq hw (f := .GPR 31#5) (by simp [Masked])) hal⟩
  cases hu : useVals ops regs s with
  | nil => simp [withQMem, hu] at hsem
  | cons v us =>
    cases ha : amodeAddr ctx.slotBase am 16 us w with
    | none => simp [withQMem, hu, ha] at hsem
    | some a =>
      by_cases hr : Avoids F 16 a
      · simp only [hu, withQMem, ha, ite_eq_left hr, ite_eq_left hg] at hsem
        exact os_qStore d fl (qMemAddr_of_amodeAddr ha)
          c wh ops regs i' s w outs w' hops hst hasg hw hal herr (hu.symm ▸ hsem)
      · simp [withQMem, hu, ha, hr] at hsem

end E2E
