import FV.E2E.ProbeOffMachine
import FV.Backend.Proof.IselMemArm

namespace Backend.ProbeOff
open Backend.Proof E2E

/-- The scalar memory leaf forms supported by the checker. -/
inductive SlotAccess where
  | load | store | roundTrip
  deriving DecidableEq, Repr

def SlotAccess.writes : SlotAccess → Bool
  | .load => false
  | _ => true

def SlotAccess.returns : SlotAccess → Bool
  | .store => false
  | _ => true

private def idx (off : Nat) : Insn := .logicImm .orr true (.x 16) .xzr off
private def indexLines (off : Nat) : List Line := if off < 256 then [] else [.ins (idx off)]
private def mode (off : Nat) : AMode :=
  if off < 256 then .unscaled .sp off else .regExtended .sp (.x 16) .sxtx
private def insn (load : Bool) (off : Nat) : Insn :=
  if load then .load .uload64 (.x 0) (mode off) else .store .store64 (.x 0) (mode off)
private def accessLines (load : Bool) (off : Nat) : List Line := indexLines off ++ [.ins (insn load off)]

def SlotAccess.lines (kind : SlotAccess) (off : Nat) : List Line :=
  match kind with
  | .load => accessLines true off
  | .store => accessLines false off
  | .roundTrip => accessLines false off ++ accessLines true off

/-- Large offsets are accepted only if the emitted single logical-immediate instruction encodes
that exact offset. No special offset or function name is built in. -/
def slotOffsetOK (off : Nat) : Bool := off < 256 || bitmaskOk 64 true off (BitVec.ofNat 64 off)

private def keep (u v : Arm.ArmState) : Prop :=
  ∀ f, f ≠ .PC → f ≠ .GPR 0#5 → f ≠ .GPR 16#5 → Arm.r f v = Arm.r f u

private theorem keep_trans {u v w : Arm.ArmState} (h : keep u v) (g : keep v w) : keep u w :=
  fun f hp h0 h16 => (g f hp h0 h16).trans (h f hp h0 h16)

private def addr (u : Arm.ArmState) (off : Nat) : BitVec 64 := spOf u + BitVec.ofNat 64 off

private theorem one_step {env : Env} {i : Insn} {a : Arm.ArmInst} {u v : Arm.ArmState}
    (hi : i.toArmInst env = .ok a) (he : Arm.exec_inst a u = v)
    (hp : Arm.r .PC v = Arm.r .PC u + 4#64) (herr : Arm.r .ERR v = Arm.r .ERR u) :
    StepsOk env [.ins i] u v := by
  rw [← he] at hp herr ⊢
  exact steps_cons hi hp herr (Arm.ProgKeep.exec_inst_program _ _) rfl

private theorem prefix_exec (env : Env) (off : Nat) (hok : slotOffsetOK off = true) (u : Arm.ArmState) :
    ∃ v, StepsOk env (indexLines off) u v ∧ keep u v ∧ v.mem = u.mem ∧ xreg 0 v = xreg 0 u ∧
      (mode off).addr ⟨0, 0⟩ 8 v = addr u off := by
  by_cases h : off < 256
  · refine ⟨u, ?_, fun _ _ _ _ => rfl, rfl, rfl, ?_⟩
    · simp [indexLines, h]; rfl
    · simp [mode, h, AMode.addr, regX, addr, spOf, BitVec.ofInt_natCast]
  · have hb : bitmaskOk 64 true off (BitVec.ofNat 64 off) = true := by simpa [slotOffsetOK, h] using hok
    obtain ⟨a, ha, he⟩ := LoadConstant.exec_orr (n := 16) (by decide) hb env
    let v := Arm.w .PC (Arm.r .PC u + 4#64) (Arm.w (.GPR 16#5) (BitVec.ofNat 64 off) u)
    have hExec : Arm.exec_inst a u = v := he u
    refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [indexLines, h, ite_false]
      exact one_step ha hExec (by simp [v, Arm.r_of_w_same]) (by simp [v, Arm.r_of_w_different])
    · intro f hp _ h16; simp [v, Arm.r_of_w_different hp, Arm.r_of_w_different h16]
    · simp [v, Arm.ArmState.mem_w_eq_mem]
    · simp [v, xreg, Arm.r_of_w_different]
    · simp [mode, h, AMode.addr, regX, addr, spOf, v, Arm.r_of_w_different,
        Arm.r_of_w_same, ExtendOp.bits, sxtx_id, rnum]

private theorem mode_final (off : Nat) : FinalAM 8 (mode off) := by
  by_cases h : off < 256
  · simp [mode, h, FinalAM, BaseOk]; omega
  · simp [mode, h, FinalAM, BaseOk, IdxOk]

private theorem load_exec (env : Env) (off : Nat) (hok : slotOffsetOK off = true)
    (u : Arm.ArmState) (hal : Arm.CheckSPAlignment u) :
    ∃ w, StepsOk env (accessLines true off) u w ∧ keep u w ∧ w.mem = u.mem ∧
      xreg 0 w = Arm.read_mem_bytes 8 (addr u off) u := by
  obtain ⟨v, hp, hk, hm, _, haddr⟩ := prefix_exec env off hok u
  have hals : Arm.CheckSPAlignment v := by
    rw [checkSP_iff, show spOf v = spOf u from hk _ (by decide) (by decide) (by decide)]
    rwa [checkSP_iff] at hal
  let e := {env with pc := env.pc + 4 * (indexLines off).length}
  obtain ⟨a, ha, he⟩ := exec_load_line e ⟨0, 0⟩ .uload64 (by decide) 0 (by decide)
    (mode off) (mode_final off) v (fun _ => hals)
  simp only [LoadOp.bytes, haddr] at he
  refine ⟨Arm.exec_inst a v, StepsOk.append hp (one_step ha rfl ?_ ?_), ?_, ?_, ?_⟩
  · rw [he]; exact Arm.r_of_w_same
  · simp [he, Arm.r_of_w_different]
  · apply keep_trans hk
    intro f hpc h0 _; simp [he, Arm.r_of_w_different hpc, Arm.r_of_w_different h0]
  · simp [he, Arm.ArmState.mem_w_eq_mem, hm]
  · have eq := read_mem_bytes_congr 8 (addr u off) (fun _ _ => congrFun hm _)
    simpa [he, xreg, Arm.r_of_w_same, Arm.r_of_w_different, ldX] using eq

private def writeSlot (u : Arm.ArmState) (off : Nat) : Arm.ArmState :=
  Arm.write_mem_bytes 8 (addr u off) (xreg 0 u) u

private theorem store_exec (env : Env) (off : Nat) (hok : slotOffsetOK off = true)
    (u : Arm.ArmState) (hal : Arm.CheckSPAlignment u) :
    ∃ w, StepsOk env (accessLines false off) u w ∧ keep u w ∧ w.mem = (writeSlot u off).mem ∧
      xreg 0 w = xreg 0 u := by
  obtain ⟨v, hp, hk, hm, h0, haddr⟩ := prefix_exec env off hok u
  have hals : Arm.CheckSPAlignment v := by
    rw [checkSP_iff, show spOf v = spOf u from hk _ (by decide) (by decide) (by decide)]
    rwa [checkSP_iff] at hal
  let e := {env with pc := env.pc + 4 * (indexLines off).length}
  obtain ⟨a, ha, he⟩ := exec_store_line e ⟨0, 0⟩ .store64 (by decide) 0 (by decide)
    (mode off) (mode_final off) v (fun _ => hals)
  simp only [StoreOp.bytes, haddr, BitVec.setWidth_eq] at he
  change Arm.exec_inst a v = Arm.w .PC (Arm.r .PC v + 4#64)
    (Arm.write_mem_bytes 8 (addr u off) (xreg 0 v) v) at he
  rw [h0] at he
  refine ⟨Arm.exec_inst a v, StepsOk.append hp (one_step ha rfl ?_ ?_), ?_, ?_, ?_⟩
  · rw [he]; exact Arm.r_of_w_same
  · simp [he, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]
  · apply keep_trans hk
    intro f hpc _ _; simp [he, Arm.r_of_w_different hpc, Arm.r_of_write_mem_bytes]
  · simp [he, Arm.ArmState.mem_w_eq_mem, Arm.Memory.write_mem_bytes_eq_mem_write_bytes, writeSlot, hm]
  · simpa [he, xreg, Arm.r_of_w_different, Arm.r_of_write_mem_bytes] using h0

def SlotAccess.post (kind : SlotAccess) (off : Nat) (u : Arm.ArmState) : BitVec 64 :=
  if kind.writes then xreg 0 u else Arm.read_mem_bytes 8 (addr u off) u

def SlotAccess.postMem (kind : SlotAccess) (off : Nat) (u : Arm.ArmState) : Arm.ArmState :=
  if kind.writes then writeSlot u off else u

private theorem access_exec (kind : SlotAccess) (off : Nat) (hok : slotOffsetOK off = true)
    (env : Env) (u : Arm.ArmState) (hal : Arm.CheckSPAlignment u) :
    ∃ w, StepsOk env (kind.lines off) u w ∧ keep u w ∧ w.mem = (kind.postMem off u).mem ∧
      xreg 0 w = kind.post off u := by
  cases kind with
  | load => exact load_exec env off hok u hal
  | store => exact store_exec env off hok u hal
  | roundTrip =>
    obtain ⟨v, hp, hk, hm, h0⟩ := store_exec env off hok u hal
    have hsp : spOf v = spOf u := hk _ (by decide) (by decide) (by decide)
    have hals : Arm.CheckSPAlignment v := by rw [checkSP_iff, hsp]; rwa [checkSP_iff] at hal
    obtain ⟨w, hl, hkw, hmw, hw⟩ := load_exec
      {env with pc := env.pc + 4 * (accessLines false off).length} off hok v hals
    refine ⟨w, StepsOk.append hp hl, keep_trans hk hkw, hmw.trans hm, ?_⟩
    have haddr : addr v off = addr u off := by simp [addr, hsp]
    change xreg 0 w = xreg 0 u
    rw [hw, haddr, read_mem_bytes_congr 8 _ (fun _ _ => congrFun hm _)]
    exact Arm.read_mem_bytes_of_write_mem_bytes_same (by decide) ..

/-- Under the available-stack premise, the frame-base arithmetic does not wrap. -/
theorem bodySp_toNat {s : Arm.ArmState} {size : Nat} (hroom : size + 16 ≤ (spOf s).toNat) :
    (spOf s - 16#64 - BitVec.ofNat 64 size).toNat = (spOf s).toNat - 16 - size := by
  have hs : size < 2 ^ 64 := by have := (spOf s).isLt; omega
  have h16 : (16#64 : BitVec 64) ≤ spOf s := by simpa [BitVec.le_def] using (show 16 ≤ (spOf s).toNat by omega)
  have he := BitVec.toNat_sub_of_le h16
  have hsize : BitVec.ofNat 64 size ≤ spOf s - 16#64 := by
    rw [BitVec.le_def, he]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
    change size ≤ (spOf s).toNat - 16
    omega
  rw [BitVec.toNat_sub_of_le hsize, he]
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]

private theorem record_toNat {s : Arm.ArmState} {j : Nat} (hj : j < 16)
    (hroom : 16 ≤ (spOf s).toNat) :
    (spOf s - 16#64 + BitVec.ofNat 64 j).toNat = (spOf s).toNat - 16 + j := by
  have h16 : (16#64 : BitVec 64) ≤ spOf s := by simpa [BitVec.le_def] using hroom
  have he := BitVec.toNat_sub_of_le h16
  have hh := (spOf s).isLt
  rw [BitVec.toNat_add, he]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by change (spOf s).toNat - 16 + j < 2^64; omega)

theorem slotAddr_toNat {u s : Arm.ArmState} {size off : Nat}
    (hsp : spOf u = spOf s - 16#64 - BitVec.ofNat 64 size)
    (hroom : size + 16 ≤ (spOf s).toNat) (hoff : off + 8 ≤ size) :
    (addr u off).toNat = (spOf s).toNat - 16 - size + off := by
  have hh := (spOf s).isLt
  rw [addr, BitVec.toNat_add, hsp, bodySp_toNat hroom, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

/-- The machine body's access is below, and cannot corrupt, the saved frame record. -/
theorem slot_run {fa : FnAsm} {fb : FnBin} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {size off : Nat} {l : Lbl} {kind : SlotAccess}
    (hl : fa.layout = .ok fb) (hshape : fa.lines.toList = .label l :: leafLines size (kind.lines off))
    (hent : AbiEntry fb base ra s) (hroom : size + 16 ≤ (spOf s).toNat) (hal : size % 16 = 0)
    (hoff : off + 8 ≤ size) (hok : slotOffsetOK off = true) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧
      ∃ u, spOf u = spOf s - 16#64 - BitVec.ofNat 64 size ∧ xreg 0 u = xreg 0 s ∧
        (∀ a, (∀ j < 16, a ≠ spOf s - 16#64 + BitVec.ofNat 64 j) → u.mem a = s.mem a) ∧
        xreg 0 (runX (ArmStepX X H fa) n s) = kind.post off u ∧
        (runX (ArmStepX X H fa) n s).mem = (kind.postMem off u).mem := by
  apply leaf_run_effect hl hshape hent hroom hal
  · cases kind <;> by_cases h : off < 256 <;>
      simp [SlotAccess.lines, accessLines, indexLines, h, insn, idx, Insn.hooked]
  · intro env u hu hsp
    obtain ⟨w, hw, hk, hm, hx⟩ := access_exec kind off hok env u hu
    refine ⟨w, hw, hk _ (by decide) (by decide) (by decide), hk, ?_, hx, hm⟩
    intro j hj
    rw [hm, SlotAccess.postMem]
    split
    · have hs := (spOf s).isLt
      have hrec := record_toNat hj (by omega : 16 ≤ (spOf s).toNat)
      have ha := slotAddr_toNat hsp hroom hoff
      have hlim : (addr u off).toNat + 8 ≤ 2 ^ 64 := by rw [ha]; omega
      have hsep : ¬ ((addr u off).toNat ≤ (spOf s - 16#64 + BitVec.ofNat 64 j).toNat ∧
          (spOf s - 16#64 + BitVec.ofNat 64 j).toNat < (addr u off).toNat + 8) := by
        rw [hrec, ha]; omega
      simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq, ite_eq_right hsep,
        Arm.ArmState.read_mem_eq_mem_read, Arm.Memory.read, Arm.read_store, writeSlot]
        using read_mem_write_mem_bytes (A := (addr u off).toNat)
          (a := (spOf s - 16#64 + BitVec.ofNat 64 j).toNat) (xreg 0 u) u hlim
          (BitVec.isLt _)
    · rfl

end Backend.ProbeOff
