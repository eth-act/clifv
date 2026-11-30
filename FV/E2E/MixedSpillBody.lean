import FV.E2E.RegLevelJT
import FV.E2E.RegLevelFrame
import FV.Backend.Proof.IselMemArm

namespace E2E.MixedSpill
open Backend Backend.Proof

/-- Registers outside the frame record and SP. -/
abbrev Gpr := Fin 29

/-- Only caller-save registers or registers saved by the checked frame may be written. -/
structure Dst (saves : List Reg) where
  reg : Gpr
  writable : reg.val < 19 ∨ .x reg.val ∈ saves

/-- Eight-byte cells in the private locals region, never in the saved-register area.
Both supported encodings have identical addresses; alignment makes distinct cells disjoint. -/
structure Cell (locals : Nat) where
  word : Nat
  scaled : Bool
  fits : 8 * word + 8 ≤ locals
  encodes : if scaled then word < 4096 else 8 * word < 256

def Cell.mode {locals : Nat} (c : Cell locals) : AMode :=
  if c.scaled then .unsignedOffset .sp (8 * c.word) else .unscaled .sp (8 * c.word : Nat)

private theorem Cell.final {locals : Nat} (c : Cell locals) : FinalAM 8 c.mode := by
  have h := c.encodes
  cases hs : c.scaled <;> simp [Cell.mode, hs, FinalAM, BaseOk, Nat.mul_comm 8] at h ⊢ <;> omega

private def cellAddr (sp : BitVec 64) (word : Nat) : BitVec 64 := sp + BitVec.ofNat 64 (8 * word)

private theorem Cell.addr {locals : Nat} (c : Cell locals) (ctx : FnCtx) (s : Arm.ArmState) :
    c.mode.addr ctx 8 s = cellAddr (spOf s) c.word := by
  cases hs : c.scaled <;> simp [Cell.mode, hs, AMode.addr, regX, cellAddr]
  change BitVec.ofInt 64 (Int.ofNat (8 * c.word)) = BitVec.ofNat 64 (8 * c.word)
  exact BitVec.ofInt_natCast ..

inductive Op (saves : List Reg) (locals : Nat) where
  | movz (d : Dst saves) (bits : Fin 65536) (shift : Fin 4)
  | addi (d : Dst saves) (a : Gpr) (imm : Imm12) (valid : imm.bits < 4096)
  | add (d : Dst saves) (a b : Gpr)
  | load (d : Dst saves) (c : Cell locals)
  | store (r : Gpr) (c : Cell locals)

def Op.insn {saves : List Reg} {locals : Nat} : Op saves locals → Insn
  | .movz d c j => .movWide .movZ true (.x d.reg.val) ⟨c.val, j.val⟩
  | .addi d a imm _ => .aluImm12 .add true (.x d.reg.val) (.x a.val) imm
  | .add d a b => .aluRRR .add true (.x d.reg.val) (.x a.val) (.x b.val)
  | .load d c => .load .uload64 (.x d.reg.val) c.mode
  | .store r c => .store .store64 (.x r.val) c.mode

def Op.line {saves : List Reg} {locals : Nat} (o : Op saves locals) : Line := .ins o.insn

theorem Op.isPlain {saves : List Reg} {locals : Nat} (o : Op saves locals) :
    o.insn.hooked = false := by cases o <;> rfl

private def gpr? (n : Nat) : Option Gpr := if h : n < 29 then some ⟨n, h⟩ else none

private def dst? (saves : List Reg) (n : Nat) : Option (Dst saves) := do
  let r ← gpr? n
  if h : r.val < 19 ∨ .x r.val ∈ saves then some ⟨r, h⟩ else none

private def cell? (locals off : Nat) (scaled : Bool) : Option (Cell locals) :=
  if h : off % 8 = 0 ∧ off + 8 ≤ locals ∧ (if scaled then off / 8 < 4096 else off < 256) then
    have e : 8 * (off / 8) = off := by omega
    some ⟨off / 8, scaled, by rw [e]; exact h.2.1, by rw [e]; exact h.2.2⟩
  else none

private def address? (locals : Nat) : AMode → Option (Cell locals)
  | .unsignedOffset .sp n => cell? locals n true
  | .unscaled .sp n => if 0 ≤ n then cell? locals n.toNat false else none
  | _ => none

def parseOp (saves : List Reg) (locals : Nat) : Line → Option (Op saves locals)
  | .ins (.movWide .movZ true (.x d) ⟨c, j⟩) none => do
    let r ← dst? saves d
    if h : c < 65536 ∧ j < 4 then some (.movz r ⟨c, h.1⟩ ⟨j, h.2⟩) else none
  | .ins (.aluImm12 .add true (.x d) (.x r) imm) none => do
    let dst ← dst? saves d
    let src ← gpr? r
    if h : imm.bits < 4096 then some (.addi dst src imm h) else none
  | .ins (.aluRRR .add true (.x d) (.x a) (.x b)) none => do
    return .add (← dst? saves d) (← gpr? a) (← gpr? b)
  | .ins (.load .uload64 (.x d) m) none => do
    return .load (← dst? saves d) (← address? locals m)
  | .ins (.store .store64 (.x r) m) none => do
    return .store (← gpr? r) (← address? locals m)
  | _ => none

/-- Unknown registers and uninitialized cells have no entry. The sole symbolic input may
move through the spill area, but only known constants are eligible for arithmetic. -/
inductive Value where
  | arg
  | const (v : BitVec 64)
  deriving DecidableEq

def Value.eval (arg : BitVec 64) : Value → BitVec 64
  | .arg => arg
  | .const v => v

structure Model where
  regs : Array (Option Value)
  slots : Std.HashMap Nat Value

def Model.get (m : Model) (r : Gpr) : Option Value := m.regs[r.val]?.join

def Model.set (m : Model) (r : Gpr) (v : Value) : Model :=
  { m with regs := m.regs.set! r.val (some v) }

def Model.init : Model := ⟨(Array.replicate 29 none).set! 0 (some .arg), {}⟩

private def movValue (d : Gpr) (c : Fin 65536) (j : Fin 4) : BitVec 64 :=
  LoadConstant.lcVal (.movWide .movZ true (.x d.val) ⟨c.val, j.val⟩) 0

def Model.step {saves : List Reg} {locals : Nat} (m : Model) : Op saves locals → Option Model
  | .movz d c j => some (m.set d.reg (.const (movValue d.reg c j)))
  | .addi d a imm _ => do
    let .const x ← m.get a | none
    return m.set d.reg (.const (x + BitVec.ofNat 64 imm.value))
  | .add d a b => do
    let .const x ← m.get a | none
    let .const y ← m.get b | none
    return m.set d.reg (.const (x + y))
  | .load d c => do
    let v ← m.slots[c.word]?
    return m.set d.reg v
  | .store r c => do
    let v ← m.get r
    return { m with slots := m.slots.insert c.word v }

def Model.scan {saves : List Reg} {locals : Nat} (m : Model) : List (Op saves locals) → Option Model
  | [] => some m
  | o :: os => (m.step o).bind fun m' => m'.scan os

private def stepPC (s t : Arm.ArmState) : Arm.ArmState := Arm.w .PC (Arm.r .PC s + 4#64) t
private def put (s : Arm.ArmState) (r : Gpr) (v : BitVec 64) : Arm.ArmState :=
  stepPC s (Arm.w (.GPR (rnum r.val)) v s)
private def save (s : Arm.ArmState) (word : Nat) (v : BitVec 64) : Arm.ArmState :=
  stepPC s (Arm.write_mem_bytes 8 (cellAddr (spOf s) word) v s)

private theorem write_addi (env : Env) (d a : Gpr) (imm : Imm12) (h : imm.bits < 4096)
    (s : Arm.ArmState) :
    ∃ i, (Insn.aluImm12 .add true (.x d.val) (.x a.val) imm).toArmInst env = .ok i ∧
      Arm.exec_inst i s = put s d (xreg a.val s + BitVec.ofNat 64 imm.value) := by
  have hd : d.val ≤ 30 := by have := d.isLt; omega
  have ha : a.val ≤ 30 := by have := a.isLt; omega
  refine ⟨_, by simp [csimp_rules, hd, ha, h, pure, Except.pure]; rfl, ?_⟩
  simp [csimp_rules, ne31_of d.isLt, Arm.fst_AddWithCarry_eq_add, imm12_bv h, xreg, rnum, put, stepPC]
  exact Arm.w_of_w_commute (by simp)

private theorem put_ok {env : Env} {i : Insn} {s : Arm.ArmState} {r : Gpr} {x : BitVec 64}
    (h : ∃ ai, i.toArmInst env = .ok ai ∧ Arm.exec_inst ai s = put s r x) :
    StepsOk env [.ins i] s (put s r x) := by
  obtain ⟨a, ha, he⟩ := h
  rw [← he]
  refine steps_one ha ?_ ?_ ?_ <;>
    simp [he, put, stepPC, Arm.r_of_w_same, Arm.r_of_w_different, Arm.w_program]

private theorem save_ok {env : Env} {i : Insn} {s : Arm.ArmState} {k : Nat} {x : BitVec 64}
    (h : ∃ ai, i.toArmInst env = .ok ai ∧ Arm.exec_inst ai s = save s k x) :
    StepsOk env [.ins i] s (save s k x) := by
  obtain ⟨a, ha, he⟩ := h
  rw [← he]
  refine steps_one ha ?_ ?_ ?_ <;>
    simp [he, save, stepPC, Arm.r_of_w_same, Arm.r_of_w_different, Arm.r_of_write_mem_bytes,
      Arm.w_program, Arm.write_mem_bytes_program]

/-- The body keeps unsaved callee-save registers, SP and all SIMD registers and has no
write effects outside its locals (including no effect on the saved-register area). -/
structure BodyKeep (saves : List Reg) (locals : Nat) (s t : Arm.ArmState) : Prop where
  sp : spOf t = spOf s
  gpr : ∀ n, 19 ≤ n → n < 29 → .x n ∉ saves → xreg n t = xreg n s
  simd : ∀ n : BitVec 5, Arm.r (.SFP n) t = Arm.r (.SFP n) s
  mem : ∀ a : BitVec 64, ¬ ((spOf s).toNat ≤ a.toNat ∧ a.toNat < (spOf s).toNat + locals) →
    t.mem a = s.mem a

private theorem BodyKeep.refl (saves : List Reg) (locals : Nat) (s : Arm.ArmState) :
    BodyKeep saves locals s s := ⟨rfl, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

private theorem BodyKeep.trans {saves : List Reg} {locals : Nat} {s t u : Arm.ArmState}
    (a : BodyKeep saves locals s t) (b : BodyKeep saves locals t u) : BodyKeep saves locals s u :=
  ⟨b.sp.trans a.sp, fun n h₁ h₂ h₃ => (b.gpr n h₁ h₂ h₃).trans (a.gpr n h₁ h₂ h₃),
    fun n => (b.simd n).trans (a.simd n), fun x h => (b.mem x (by rw [a.sp]; exact h)).trans (a.mem x h)⟩

private theorem rfield_ne {a b : Nat} (ha : a < 32) (hb : b < 32) (h : a ≠ b) :
    Arm.StateField.GPR (rnum a) ≠ .GPR (rnum b) := fun e => rnum_ne ha hb h (Arm.StateField.GPR.inj e)

private theorem put_keeps {saves : List Reg} (locals : Nat) (s : Arm.ArmState) (d : Dst saves)
    (x : BitVec 64) : BodyKeep saves locals s (put s d.reg x) := by
  have hd := d.reg.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := rfield_ne (a := 31) (b := d.reg.val) (by decide) (by omega) (by omega)
    change Arm.r (.GPR (rnum 31)) (stepPC s (Arm.w (.GPR (rnum d.reg.val)) x s)) = _
    rw [stepPC, Arm.r_of_w_different (by simp), Arm.r_of_w_different h]
    rfl
  · intro n hl hn hs
    have h : n ≠ d.reg.val := fun e => by
      rw [e] at hl hs
      exact d.writable.elim (by omega) hs
    change Arm.r (.GPR (rnum n)) (stepPC s (Arm.w (.GPR (rnum d.reg.val)) x s)) = _
    rw [stepPC, Arm.r_of_w_different (by simp), Arm.r_of_w_different (rfield_ne (by omega) (by omega) h)]
    rfl
  · intro n
    simp [put, stepPC, Arm.r_of_w_different]
  · intro a _
    simp [put, stepPC, Arm.ArmState.mem_w_eq_mem]

private theorem cell_toNat (b : BitVec 64) (k : Nat) (h : b.toNat + 8 * k < 2^64) :
    (cellAddr b k).toNat = b.toNat + 8 * k := by
  simp [cellAddr, BitVec.toNat_add, Nat.mod_eq_of_lt (show 8 * k < 2^64 by omega), Nat.mod_eq_of_lt h]

private theorem byte_toNat (a : BitVec 64) (j : Nat) (h : a.toNat + j < 2^64) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt h]

private theorem save_outside {s : Arm.ArmState} {k : Nat} {v : BitVec 64} {a : BitVec 64}
    (hw : (spOf s).toNat + 8 * k + 8 ≤ 2^64)
    (ha : ¬ ((spOf s).toNat + 8 * k ≤ a.toNat ∧ a.toNat < (spOf s).toNat + 8 * k + 8)) :
    (save s k v).mem a = s.mem a := by
  have h := read_mem_write_mem_bytes (n := 8) (A := (cellAddr (spOf s) k).toNat) (a := a.toNat) v s
    (by rw [cell_toNat _ _ (by omega)]; exact hw) a.isLt
  rw [cell_toNat _ _ (by omega), ite_eq_right ha] at h
  have e : BitVec.ofNat 64 ((spOf s).toNat + 8 * k) = cellAddr (spOf s) k := by
    rw [← cell_toNat _ _ (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  simpa only [e, BitVec.ofNat_toNat, BitVec.setWidth_eq, Arm.ArmState.read_mem_eq_mem_read,
    Arm.Memory.read, Arm.read_store, save, stepPC, Arm.ArmState.mem_w_eq_mem] using h

private theorem save_keeps {saves : List Reg} {locals : Nat} (s : Arm.ArmState) (c : Cell locals)
    (x : BitVec 64) (h : (spOf s).toNat + locals ≤ 2^64) :
    BodyKeep saves locals s (save s c.word x) := by
  have hf := c.fits
  refine ⟨?_, ?_, ?_, fun a ha => save_outside (by omega) (fun hb => ha (by omega))⟩
  · simp [spOf, save, stepPC, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]
  · intro n _ _ _
    simp [xreg, save, stepPC, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]
  · intro n
    simp [save, stepPC, Arm.r_of_w_different, Arm.r_of_write_mem_bytes]

private structure Model.Agrees (arg : BitVec 64) (locals : Nat) (m : Model) (s : Arm.ArmState) : Prop where
  size : m.regs.size = 29
  regs : ∀ r v, m.get r = some v → xreg r.val s = v.eval arg
  slots : ∀ k v, m.slots[k]? = some v →
    8 * k + 8 ≤ locals ∧ Arm.read_mem_bytes 8 (cellAddr (spOf s) k) s = v.eval arg

private theorem agrees_init (locals : Nat) (s : Arm.ArmState) : Model.init.Agrees (xreg 0 s) locals s := by
  refine ⟨by simp [Model.init, Array.set!_eq_setIfInBounds], ?_, by simp [Model.init]⟩
  intro r v h
  simp only [Model.get, Model.init, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
    Array.size_replicate, Nat.zero_lt_succ] at h
  by_cases e : 0 = r.val
  · simp [e] at h
    rw [← e, ← h]
    rfl
  · simp [e, r.isLt] at h

private theorem agrees_put {saves : List Reg} {arg : BitVec 64} {locals : Nat} {m : Model}
    {s : Arm.ArmState} (hm : m.Agrees arg locals s) (d : Dst saves) (v : Value) :
    (m.set d.reg v).Agrees arg locals (put s d.reg (v.eval arg)) := by
  have hd := d.reg.isLt
  have hk := put_keeps locals s d (v.eval arg)
  refine ⟨by simp [Model.set, Array.set!_eq_setIfInBounds, hm.size], ?_, ?_⟩
  · intro r q h
    simp only [Model.get, Model.set, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      hm.size, hd] at h
    by_cases e : d.reg.val = r.val
    · simp [e] at h
      simp [xreg, put, stepPC, ← e, ← h, rnum, Arm.r_of_w_different]
    · simp [e] at h
      have hr : Arm.StateField.GPR (rnum r.val) ≠ .GPR (rnum d.reg.val) :=
        rfield_ne (by have := r.isLt; omega) (by omega) (Ne.symm e)
      exact (show xreg r.val (put s d.reg (v.eval arg)) = xreg r.val s by
        change Arm.r (.GPR (rnum r.val)) (stepPC s (Arm.w (.GPR (rnum d.reg.val)) (v.eval arg) s)) = _
        rw [stepPC, Arm.r_of_w_different (by simp), Arm.r_of_w_different hr]
        rfl).trans (hm.regs _ _ h)
  · intro k q h
    obtain ⟨hf, hr⟩ := hm.slots k q h
    refine ⟨hf, ?_⟩
    rw [hk.sp, ← hr]
    exact read_mem_bytes_congr 8 _ fun _ _ => by simp [put, stepPC, Arm.ArmState.mem_w_eq_mem]

private theorem agrees_save {saves : List Reg} {arg : BitVec 64} {locals : Nat} {m : Model}
    {s : Arm.ArmState} (hm : m.Agrees arg locals s) (c : Cell locals) (v : Value)
    (hw : (spOf s).toNat + locals ≤ 2^64) :
    ({m with slots := m.slots.insert c.word v} : Model).Agrees arg locals (save s c.word (v.eval arg)) := by
  have hf := c.fits
  have hk := save_keeps (saves := saves) s c (v.eval arg) hw
  refine ⟨hm.size, ?_, ?_⟩
  · intro r q h
    simpa [save, stepPC, xreg, Arm.r_of_w_different, Arm.r_of_write_mem_bytes] using hm.regs r q h
  · intro j q h
    change (m.slots.insert c.word v)[j]? = some q at h
    by_cases e : c.word = j
    · subst j
      simp at h
      subst q
      refine ⟨hf, ?_⟩
      rw [hk.sp]
      apply Eq.trans (read_mem_bytes_congr 8 _ (t := Arm.write_mem_bytes 8 (cellAddr (spOf s) c.word)
        (v.eval arg) s) fun _ _ => by simp [save, stepPC, Arm.ArmState.mem_w_eq_mem])
      exact Arm.read_mem_bytes_of_write_mem_bytes_same (by decide)
    · simp [Std.HashMap.getElem?_insert, e] at h
      obtain ⟨hj, hread⟩ := hm.slots j q h
      refine ⟨hj, ?_⟩
      rw [hk.sp, ← hread]
      apply read_mem_bytes_congr 8 _
      intro k hlt
      apply save_outside (by omega)
      rw [byte_toNat _ _ (by rw [cell_toNat _ _ (by omega)]; omega), cell_toNat _ _ (by omega)]
      omega

private theorem Model.step_sound {saves : List Reg} {locals : Nat} {m m' : Model}
    {o : Op saves locals} (h : m.step o = some m') {arg : BitVec 64} {s : Arm.ArmState}
    (hm : m.Agrees arg locals s) (env : Env) (ha : Arm.CheckSPAlignment s)
    (hw : (spOf s).toNat + locals ≤ 2^64) :
    ∃ t, StepsOk env [o.line] s t ∧ BodyKeep saves locals s t ∧ m'.Agrees arg locals t := by
  cases o with
  | movz d c j =>
    cases h
    refine ⟨_, put_ok ?_, put_keeps locals s d _, agrees_put hm d _⟩
    obtain ⟨a, hh, he⟩ := LoadConstant.exec_movWide (n := d.reg.val) (c := c.val) (i := j.val)
      (by have := d.reg.isLt; omega) c.isLt .movZ (.inl rfl) true j.isLt env
    exact ⟨a, hh, he s⟩
  | addi d r imm hb =>
    cases hr : m.get r with
    | none => simp [Model.step, hr] at h
    | some q =>
      cases q with
      | arg => simp [Model.step, hr] at h
      | const x =>
        simp [Model.step, hr] at h
        subst m'
        refine ⟨_, put_ok ?_, put_keeps locals s d _, agrees_put hm d _⟩
        simpa [Op.insn, hm.regs r _ hr, Value.eval] using write_addi env d.reg r imm hb s
  | add d r q =>
    cases hr : m.get r with
    | none => simp [Model.step, hr] at h
    | some vx =>
      cases vx with
      | arg => simp [Model.step, hr] at h
      | const x =>
        cases hq : m.get q with
        | none => simp [Model.step, hr, hq] at h
        | some vy =>
          cases vy with
          | arg => simp [Model.step, hr, hq] at h
          | const y =>
            simp [Model.step, hr, hq] at h
            subst m'
            refine ⟨_, put_ok ?_, put_keeps locals s d _, agrees_put hm d _⟩
            obtain ⟨a, he, hh⟩ := exec_add64 env d.reg.isLt r.isLt q.isLt s
            refine ⟨a, he, ?_⟩
            rw [hh, Arm.w_of_w_commute (show Arm.StateField.GPR (rnum d.reg.val) ≠ .PC by simp)]
            change put s d.reg (xreg r.val s + xreg q.val s) = put s d.reg (x + y)
            rw [hm.regs r _ hr, hm.regs q _ hq]
            rfl
  | load d c =>
    cases hc : m.slots[c.word]? with
    | none => simp [Model.step, hc] at h
    | some v =>
      simp [Model.step, hc] at h
      subst m'
      refine ⟨_, put_ok ?_, put_keeps locals s d _, agrees_put hm d _⟩
      obtain ⟨a, he, hh⟩ := exec_load_line env ⟨0, 0⟩ .uload64 (by decide) d.reg.val
        (by have := d.reg.isLt; omega) c.mode c.final s (fun _ => ha)
      refine ⟨a, he, ?_⟩
      rw [hh, show LoadOp.uload64.bytes = 8 from rfl, c.addr]
      exact congrArg (put s d.reg) (hm.slots _ _ hc).2
  | store r c =>
    cases hr : m.get r with
    | none => simp [Model.step, hr] at h
    | some v =>
      simp [Model.step, hr] at h
      subst m'
      refine ⟨_, save_ok ?_, save_keeps s c _ hw, agrees_save (saves := saves) hm c v hw⟩
      obtain ⟨a, he, hh⟩ := exec_store_line env ⟨0, 0⟩ .store64 (by decide) r.val
        (by have := r.isLt; omega) c.mode c.final s (fun _ => ha)
      refine ⟨a, he, ?_⟩
      rw [hh, show StoreOp.store64.bytes = 8 from rfl, c.addr, BitVec.setWidth_eq]
      exact congrArg (save s c.word) (hm.regs r _ hr)

private theorem Model.scan_sound {saves : List Reg} {locals : Nat} {os : List (Op saves locals)}
    {m m' : Model} (h : m.scan os = some m') {arg : BitVec 64} {s : Arm.ArmState}
    (hm : m.Agrees arg locals s) (env : Env) (ha : Arm.CheckSPAlignment s)
    (hw : (spOf s).toNat + locals ≤ 2^64) :
    ∃ t, StepsOk env (os.map Op.line) s t ∧ BodyKeep saves locals s t ∧ m'.Agrees arg locals t := by
  induction os generalizing m s env with
  | nil => cases h; exact ⟨s, rfl, BodyKeep.refl _ _ _, hm⟩
  | cons o os ih =>
    cases he : m.step o with
    | none => simp [Model.scan, he] at h
    | some mid =>
      have hnext : mid.scan os = some m' := by simpa [Model.scan, he] using h
      obtain ⟨u, hu, hk, hmid⟩ := Model.step_sound he hm env ha hw
      obtain ⟨t, ht, hkt, hfinal⟩ := ih hnext hmid { env with pc := env.pc + 4 }
        ((checkSP_iff u).2 (by rw [hk.sp]; exact (checkSP_iff s).1 ha)) (by rwa [hk.sp])
      exact ⟨t, StepsOk.append hu ht, hk.trans hkt, hfinal⟩

theorem body_run {saves : List Reg} {locals : Nat} {ops : List (Op saves locals)} {m : Model}
    {result : BitVec 64} (hs : Model.init.scan ops = some m)
    (h₀ : m.get 0 = some .arg) (h₁ : m.get 1 = some (.const result)) (env : Env) (s : Arm.ArmState)
    (ha : Arm.CheckSPAlignment s) (hw : (spOf s).toNat + locals ≤ 2^64) :
    ∃ t, StepsOk env (ops.map Op.line) s t ∧ BodyKeep saves locals s t ∧
      xreg 0 t = xreg 0 s ∧ xreg 1 t = result := by
  obtain ⟨t, ht, hk, h⟩ := Model.scan_sound hs (agrees_init locals s) env ha hw
  exact ⟨t, ht, hk, h.regs 0 _ h₀, h.regs 1 _ h₁⟩

end E2E.MixedSpill
