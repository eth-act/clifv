import FV.Backend.Proof.RegallocMem
import FV.Backend.Proof.RefinesInsts2
import FV.E2E.RegLevelMachine
import FV.E2E.Statement

namespace E2E.I128Count

open Backend Backend.Proof

/-- The two incoming ABI words and semantic operations used by the count code. -/
inductive Expr where
  | low | high | zero
  | rev (v : Expr)
  | clz (v : Expr)
  | shr6 (v : Expr)
  | madd (a b c : Expr)
  deriving DecidableEq

def Expr.eval (s : Arm.ArmState) : Expr → BitVec 64
  | .low => xreg 0 s
  | .high => xreg 1 s
  | .zero => 0
  | .rev v => (v.eval s).reverse
  | .clz v => (v.eval s).clz
  | .shr6 v => v.eval s >>> (6 : Nat)
  | .madd a b c => a.eval s * b.eval s + c.eval s

/-- `x0`–`x17`: only caller-saved general-purpose registers may be used. -/
abbrev Gpr := Fin 18

inductive Instr where
  | rev (d n : Gpr)
  | clz (d n : Gpr)
  | shr6 (d n : Gpr)
  | madd (d n m a : Gpr)
  | zero (d : Gpr)

def Instr.dest : Instr → Gpr
  | .rev d _ | .clz d _ | .shr6 d _ | .madd d _ _ _ | .zero d => d

def Instr.asm : Instr → Insn
  | .rev d n => .bitRR .rbit true (.x d) (.x n)
  | .clz d n => .bitRR .clz true (.x d) (.x n)
  | .shr6 d n => .shiftImm .lsr true (.x d) (.x n) 6
  | .madd d n m a => .aluRRRR .mAdd true (.x d) (.x n) (.x m) (.x a)
  | .zero d => .movWide .movZ true (.x d) ⟨0, 0⟩

def Instr.decode (i : Insn) : Option { d : Instr // i = d.asm } :=
  match i with
  | .bitRR .rbit true (.x d) (.x n) =>
    if h : d < 18 ∧ n < 18 then some ⟨.rev ⟨d, h.1⟩ ⟨n, h.2⟩, rfl⟩ else none
  | .bitRR .clz true (.x d) (.x n) =>
    if h : d < 18 ∧ n < 18 then some ⟨.clz ⟨d, h.1⟩ ⟨n, h.2⟩, rfl⟩ else none
  | .shiftImm .lsr true (.x d) (.x n) 6 =>
    if h : d < 18 ∧ n < 18 then some ⟨.shr6 ⟨d, h.1⟩ ⟨n, h.2⟩, rfl⟩ else none
  | .aluRRRR .mAdd true (.x d) (.x n) (.x m) (.x a) =>
    if h : d < 18 ∧ n < 18 ∧ m < 18 ∧ a < 18 then
      some ⟨.madd ⟨d, h.1⟩ ⟨n, h.2.1⟩ ⟨m, h.2.2.1⟩ ⟨a, h.2.2.2⟩, rfl⟩
    else none
  | .movWide .movZ true (.x d) ⟨0, 0⟩ =>
    if h : d < 18 then some ⟨.zero ⟨d, h⟩, rfl⟩ else none
  | _ => none

abbrev Regs := Vector (Option Expr) 18

def Regs.initial : Regs := (Vector.replicate 18 none).set 0 (some .low) |>.set 1 (some .high)

def Instr.symbolise (i : Instr) (r : Regs) : Option Expr :=
  match i with
  | .rev _ n => Expr.rev <$> r[n.val]
  | .clz _ n => Expr.clz <$> r[n.val]
  | .shr6 _ n => Expr.shr6 <$> r[n.val]
  | .madd _ n m a => do return .madd (← r[n.val]) (← r[m.val]) (← r[a.val])
  | .zero _ => some .zero

def Instr.eval (i : Instr) (s : Arm.ArmState) : BitVec 64 :=
  match i with
  | .rev _ n => (xreg n s).reverse
  | .clz _ n => (xreg n s).clz
  | .shr6 _ n => xreg n s >>> (6 : Nat)
  | .madd _ n m a => xreg n s * xreg m s + xreg a s
  | .zero _ => 0

private def Gpr.bits (n : Gpr) : BitVec 5 := BitVec.ofNat 5 n.val

private theorem Gpr.bound (n : Gpr) : n.val ≤ 30 := by have := n.isLt; omega

private theorem Gpr.enc (n : Gpr) : (Reg.x n).encZR = .ok n.bits := by
  simp [Reg.encZR, Gpr.bound, pure, Except.pure, Gpr.bits]

private theorem Gpr.neZr (n : Gpr) : n.bits ≠ 31#5 := ofNat5_ne31 n.bound

private theorem read_gpr (n : Gpr) (s : Arm.ArmState) : Arm.read_gpr_zr 64 n.bits s = xreg n s := by
  unfold Arm.read_gpr_zr
  rw [ite_eq_left n.neZr]
  simp [Arm.read_gpr, Gpr.bits, xreg]

/-- All supported instructions update just their destination and advance the PC. -/
def writeNext (d : Gpr) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w .PC (Arm.r .PC s + 4) (Arm.w (.GPR d.bits) v s)

private def countInst (reverse : Bool) (d n : Gpr) : Arm.Data_processing_one_source_cls :=
  { sf := 1, S := 0, opcode2 := 0, opcode := if reverse then 0 else 4, Rn := n.bits, Rd := d.bits }

private theorem shrink_right (x : BitVec 64) : bfmVal .uBfm x 6 63 = x >>> (6 : Nat) := by
  change ((x >>> (6 : Nat)).setWidth 58).setWidth 64 = x >>> (6 : Nat)
  apply BitVec.eq_of_toNat_eq
  have h := BitVec.toNat_ushiftRight_lt x 6 (by decide)
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h,
    Nat.mod_eq_of_lt (x >>> (6 : Nat)).isLt]

theorem Instr.hooked (i : Instr) : i.asm.hooked = false := by cases i <;> rfl

theorem Instr.exec (i : Instr) (env : Env) (s : Arm.ArmState) :
    ∃ a, i.asm.toArmInst env = .ok a ∧ Arm.exec_inst a s = writeNext i.dest (i.eval s) s := by
  cases i with
  | rev d n =>
    refine ⟨.DPR (.Data_processing_one_source (countInst true d n)), ?_, ?_⟩
    · simp [Instr.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, countInst,
        bind, Except.bind, pure, Except.pure] <;> rfl
    · change Arm.DPR.exec_data_processing_one_source (countInst true d n) s = _
      simp (config := {decide := true}) [countInst, Arm.DPR.exec_data_processing_one_source,
        Arm.DPR.exec_data_processing_rbit, Arm.write_gpr_zr, Arm.write_gpr, d.neZr,
        read_gpr, Arm.read_pc, Arm.write_pc, Instr.dest, Instr.eval, writeNext]
  | clz d n =>
    refine ⟨.DPR (.Data_processing_one_source (countInst false d n)), ?_, ?_⟩
    · simp [Instr.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, countInst,
        bind, Except.bind, pure, Except.pure] <;> rfl
    · change Arm.DPR.exec_data_processing_one_source (countInst false d n) s = _
      simp (config := {decide := true}) [countInst, Arm.DPR.exec_data_processing_one_source,
        Arm.DPR.exec_data_processing_clz_cls, Arm.write_gpr_zr, Arm.write_gpr, d.neZr,
        read_gpr, Arm.read_pc, Arm.write_pc, Instr.dest, Instr.eval, writeNext]
  | shr6 d n =>
    let a : Arm.Bitfield_cls :=
      { sf := 1, opc := 2, N := 1, immr := 6, imms := 63, Rn := n.bits, Rd := d.bits }
    refine ⟨.DPI (.Bitfield a), ?_, ?_⟩
    · simp [Instr.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, a,
        bind, Except.bind, pure, Except.pure] <;> rfl
    · refine (exec_bfm64 2#2 (Or.inr rfl) 6 63 (by decide) (by decide) n.bits d.bits s).trans ?_
      simp (config := {decide := true}) [Arm.write_gpr_zr, Arm.write_gpr, d.neZr,
        read_gpr, Arm.read_pc, Arm.write_pc, Instr.dest, Instr.eval, writeNext, shrink_right]
  | madd d n m a =>
    let j : Arm.Data_processing_three_source_cls :=
      { sf := 1, op54 := 0, op31 := 0, Rm := m.bits, o0 := 0, Ra := a.bits,
        Rn := n.bits, Rd := d.bits }
    refine ⟨.DPR (.Data_processing_three_source j), ?_, ?_⟩
    · simp [Instr.asm, Insn.toArmInst, Insn.armFields, d.enc, n.enc, a.enc, m.enc, j,
        bind, Except.bind, pure, Except.pure] <;> rfl
    · change Arm.DPR.exec_data_processing_three_source j s = _
      simp (config := {decide := true}) [j, Arm.DPR.exec_data_processing_three_source,
        Arm.DPR.exec_data_processing_madd, Arm.write_gpr_zr, Arm.write_gpr, d.neZr,
        read_gpr, Arm.read_pc, Arm.write_pc, Instr.dest, Instr.eval, writeNext, BitVec.add_comm]
  | zero d => exact exec_movz env d.bound (by decide : 0 < 2 ^ 16) s

/-- The map tracks only known words. Each known expression is evaluated on entry registers. -/
def Agrees (entry : Arm.ArmState) (r : Regs) (s : Arm.ArmState) : Prop :=
  ∀ (k : Gpr) e, r[k.val] = some e → xreg k s = e.eval entry

theorem Agrees.initial (s : Arm.ArmState) : Agrees s Regs.initial s := by
  intro k e hk
  by_cases h₀ : k.val = 0
  · have e₀ : k = 0 := Fin.ext h₀
    subst k
    cases hk
    rfl
  · by_cases h₁ : k.val = 1
    · have e₁ : k = 1 := Fin.ext h₁
      subst k
      cases hk
      rfl
    · simp [Regs.initial, Ne.symm h₀, Ne.symm h₁] at hk

theorem Instr.eval_symbolise {entry s : Arm.ArmState} {r : Regs} (hs : Agrees entry r s)
    {i : Instr} {e : Expr} (he : i.symbolise r = some e) : i.eval s = e.eval entry := by
  cases i with
  | rev _ n =>
    cases hn : r[n.val] <;> simp [Instr.symbolise, hn] at he
    subst e
    simp [Instr.eval, Expr.eval, hs _ _ hn]
  | clz _ n =>
    cases hn : r[n.val] <;> simp [Instr.symbolise, hn] at he
    subst e
    simp [Instr.eval, Expr.eval, hs _ _ hn]
  | shr6 _ n =>
    cases hn : r[n.val] <;> simp [Instr.symbolise, hn] at he
    subst e
    simp [Instr.eval, Expr.eval, hs _ _ hn]
  | madd _ n m a =>
    simp only [Instr.symbolise, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at he
    obtain ⟨_, hn, _, hm, _, ha, rfl⟩ := he
    simp [Instr.eval, Expr.eval, hs _ _ hn, hs _ _ hm, hs _ _ ha]
  | zero _ => cases he; rfl

theorem Agrees.write {entry s : Arm.ArmState} {r : Regs} (hs : Agrees entry r s)
    (d : Gpr) {e : Expr} {v : BitVec 64} (he : v = e.eval entry) :
    Agrees entry (r.set d.val (some e)) (writeNext d v s) := by
  intro k t hk
  simp only [xreg, writeNext, r_gpr_w_pc, r_gpr_w_gpr]
  by_cases h : d.val = k.val
  · have eq : d = k := Fin.ext h
    subst k
    simp at hk
    subst t
    simpa [Gpr.bits] using he
  · have hne : (BitVec.ofNat 5 k.val) ≠ d.bits := by
      intro e
      have eq := congrArg BitVec.toNat e
      simp [Gpr.bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := k.isLt; omega : k.val < 32),
        Nat.mod_eq_of_lt (by have := d.isLt; omega : d.val < 32)] at eq
      exact h eq.symm
    have hk' : r[k.val] = some t := by simpa [Vector.getElem_set, h] using hk
    simpa only [ite_eq_right hne, xreg] using hs k t hk'

end E2E.I128Count
