import FV.E2E.I128AmodesPair
import FV.Backend.Proof.RegallocFrame
import FV.Backend.Proof.RefinesInsts2

namespace E2E.I128Amodes

open Backend Backend.Proof I128Stack

inductive Profile where
  | base | index | sum
  deriving DecidableEq

def Profile.types : Profile → List Clif.Ty
  | .base => [.i64]
  | .index => [.i32]
  | .sum => [.i64, .i32]

def Profile.locs : Profile → List (List (ArgLoc × Nat))
  | .base => [[(.reg (.x 0), 8)]]
  | .index => [[(.reg (.x 0), 4)]]
  | .sum => [[(.reg (.x 0), 8)], [(.reg (.x 1), 4)]]

def Profile.args (p : Profile) (s : Arm.ArmState) : List Clif.Val :=
  match p with
  | .base => [⟨.i64, xreg 0 s⟩]
  | .index => [⟨.i32, (xreg 0 s).setWidth 32⟩]
  | .sum => [⟨.i64, xreg 0 s⟩, ⟨.i32, (xreg 1 s).setWidth 32⟩]

def sxtw (x : BitVec 64) : BitVec 64 := (x.setWidth 32).signExtend 64

def Profile.baseAddr (p : Profile) (s : Arm.ArmState) : BitVec 64 :=
  match p with
  | .base => xreg 0 s
  | .index => sxtw (xreg 0 s)
  | .sum => xreg 0 s + sxtw (xreg 1 s)

/-- A modular address computed by adding a fixed displacement to an ABI argument
or to a base and sign-extended index. No assertion about the pointed-to memory. -/
structure Addr where
  profile : Profile
  addend : BitVec 64
  deriving DecidableEq

def Addr.eval (a : Addr) (s : Arm.ArmState) : BitVec 64 := a.profile.baseAddr s + a.addend

def Addr.disp (a : Addr) (d : BitVec 64) : Addr := ⟨a.profile, a.addend + d⟩

theorem Addr.disp_eval (a : Addr) (d : BitVec 64) (s : Arm.ArmState) :
    (a.disp d).eval s = a.eval s + d := (BitVec.add_assoc _ _ _).symm

inductive Materialize where
  | copy
  | add (imm : Fin 4096)
  | sext
  | indexed (imm : Fin 4096)

def Materialize.addr : Materialize → Addr
  | .copy => ⟨.base, 0⟩
  | .add imm => ⟨.base, BitVec.ofNat 64 imm.val⟩
  | .sext => ⟨.index, 0⟩
  | .indexed imm => ⟨.sum, BitVec.ofNat 64 imm.val⟩

private def addImm (d n : Nat) (imm : Fin 4096) : Insn := .aluImm12 .add true (.x d) (.x n) ⟨imm.val, false⟩
private def addExt (d : Nat) : Insn := .aluRRRExtend .add true (.x d) (.x 0) (.x 1) .sxtw
private def signWord (d : Nat) : Insn := .bfm .sBfm true (.x d) (.x 0) 0 31

def Materialize.code (op : Materialize) (r : Nat) : List Line :=
  match op with
  | .copy => [.ins (.mov true (.x r) (.x 0))]
  | .add imm => [.ins (addImm r 0 imm)]
  | .sext => [.ins (signWord r)]
  | .indexed imm => [.ins (addExt r), .ins (addImm r r imm)]

theorem Materialize.hooked (op : Materialize) (r : Nat) (i : Insn) (t : Option Clif.TrapCode)
    (h : .ins i t ∈ op.code r) : i.hooked = false := by
  cases op with
  | indexed _ =>
    simp [Materialize.code] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  | _ =>
    simp [Materialize.code] at h
    obtain ⟨rfl, _⟩ := h
    rfl

private def writeAddr (r : Nat) (v : BitVec 64) (s : Arm.ArmState) : Arm.ArmState :=
  Arm.w (.GPR (rnum r)) v (Arm.w .PC (Arm.r .PC s + 4#64) s)

private theorem advance_addr {env : Env} {op : Insn} {r : Nat} {v : BitVec 64} {s : Arm.ArmState}
    (h : execLines env [.ins op] s = some (writeAddr r v s)) :
    StepsOk env [.ins op] s (writeAddr r v s) := by
  simp only [execLines] at h
  split at h
  · rename_i a ha
    split at h
    · rename_i hpc
      have he := Option.some.inj h
      rw [← he]
      exact steps_cons ha hpc (by rw [he]; simp [writeAddr, Arm.r_of_w_different])
        (Arm.ProgKeep.exec_inst_program _ _) rfl
    · cases h
  · cases h

private theorem exec_addImm (env : Env) {d n : Nat} (hd : d < 19) (hn : n < 19)
    (imm : Fin 4096) (s : Arm.ArmState) :
    execLines env [.ins (addImm d n imm)] s = some (writeAddr d (xreg n s + BitVec.ofNat 64 imm.val) s) := by
  have ed := ne31_of (show d < 29 by omega)
  have ld := le30_of (show d < 29 by omega)
  have ln := le30_of (show n < 29 by omega)
  have hbits : 0#52 ++ (⟨imm⟩ : BitVec 12) = BitVec.ofNat 64 imm.val := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_append]
    simp [Nat.mod_eq_of_lt (show imm.val < 2^64 by have := imm.isLt; omega)] <;> rfl
  simp (config := {decide := true}) [addImm, writeAddr, xreg, rnum, csimp_rules, ed, ld, ln,
    imm.isLt, Arm.fst_AddWithCarry_eq_add, hbits]

private theorem exec_addExt (env : Env) {d : Nat} (hd : d < 19) (s : Arm.ArmState) :
    execLines env [.ins (addExt d)] s = some (writeAddr d (Profile.sum.baseAddr s) s) := by
  have ed := ne31_of (show d < 29 by omega)
  have ld := le30_of (show d < 29 by omega)
  simp (config := {decide := true}) [addExt, writeAddr, Profile.baseAddr, sxtw, xreg, rnum, csimp_rules, ed, ld,
    Arm.fst_AddWithCarry_eq_add, Arm.decode_reg_extend, Arm.extend_reg, show ExtendOp.sxtw.bits = 6#3 from rfl] <;> rfl

private theorem steps_sext (env : Env) {d : Nat} (hd : d < 19) (s : Arm.ArmState) :
    StepsOk env [.ins (signWord d)] s (writeAddr d (sxtw (xreg 0 s)) s) := by
  let i : Arm.Bitfield_cls := { sf := 1, opc := 0, N := 1, immr := 0, imms := 31, Rn := 0, Rd := rnum d }
  have ha : (signWord d).toArmInst env = .ok (.DPI (.Bitfield i)) := by
    simp [signWord, Insn.toArmInst, Insn.armFields, i, Reg.encZR, rnum, show d ≤ 30 by omega,
      bind, Except.bind, pure, Except.pure] <;> rfl
  have he : Arm.exec_inst (.DPI (.Bitfield i)) s = writeAddr d (sxtw (xreg 0 s)) s := by
    refine (exec_bfm64 0 (.inl rfl) 0 31 (by decide) (by decide) 0 (rnum d) s).trans ?_
    have hw (x : BitVec 64) : bfmVal .sBfm x 0 31 = sxtw x := by simp [bfmVal, sxtw]
    have hr : rnum d ≠ 31#5 := rnum_ne (b := 31) (by omega) (by decide) (by omega)
    simp [Arm.read_gpr_zr, Arm.read_gpr, Arm.write_gpr_zr, Arm.write_gpr, Arm.read_pc,
      Arm.write_pc, Arm.r_of_w_different, hr, BitVec.setWidth_eq, writeAddr, hw, xreg]
    exact Arm.w_of_w_commute (by simp : (.PC : Arm.StateField) ≠ .GPR (rnum d))
  rw [← he]
  exact steps_cons ha (by simp [he, writeAddr, Arm.r_of_w_different, Arm.r_of_w_same])
    (by simp [he, writeAddr, Arm.r_of_w_different]) (Arm.ProgKeep.exec_inst_program _ _) rfl

private theorem steps_mov (env : Env) {r : Nat} (hr : Small r) (s : Arm.ArmState) :
    StepsOk env [.ins (.mov true (.x r) (.x 0))] s (writeAddr r (xreg 0 s) s) := by
  apply advance_addr
  have hm := exec_mov64 ⟨0, 0⟩ env (n0 := r) (n1 := 0) (by have := hr.2; omega) (by decide) s
  exact hm

theorem Materialize.steps (a : Materialize) (env : Env) {r : Nat} (hr : Small r) (s : Arm.ArmState) :
    ∃ u, StepsOk env (a.code r) s u ∧
      (∀ fld, fld ≠ .PC → fld ≠ .GPR (rnum r) → Arm.r fld u = Arm.r fld s) ∧
      u.mem = s.mem ∧ xreg r u = a.addr.eval s := by
  have non (a : Arm.ArmState) (v : BitVec 64) (fld : Arm.StateField) (hp : fld ≠ .PC)
      (hg : fld ≠ .GPR (rnum r)) : Arm.r fld (writeAddr r v a) = Arm.r fld a := by
    simp [writeAddr, Arm.r_of_w_different hp, Arm.r_of_w_different hg]
  have mem (a : Arm.ArmState) (v : BitVec 64) : (writeAddr r v a).mem = a.mem := by
    simp [writeAddr, Arm.ArmState.mem_w_eq_mem]
  have same (a : Arm.ArmState) (v : BitVec 64) : xreg r (writeAddr r v a) = v := Arm.r_of_w_same
  cases a with
  | copy =>
    exact ⟨_, steps_mov env hr s, non _ _, mem _ _, by simp [Materialize.addr, Addr.eval, Profile.baseAddr, same]⟩
  | add imm => exact ⟨_, advance_addr (exec_addImm env hr.2 (by decide) imm s), non _ _, mem _ _, same _ _⟩
  | sext =>
    exact ⟨_, steps_sext env hr.2 s, non _ _, mem _ _, by simp [Materialize.addr, Addr.eval, Profile.baseAddr, same]⟩
  | indexed imm =>
    let w := writeAddr r (Profile.sum.baseAddr s) s
    let e : Env := {env with pc := env.pc + 4}
    have h₁ := advance_addr (exec_addExt env hr.2 s)
    have h₂ := advance_addr (exec_addImm e hr.2 hr.2 imm w)
    refine ⟨_, StepsOk.append h₁ h₂, fun f hp hg => (non _ _ f hp hg).trans (non _ _ f hp hg),
      (mem _ _).trans (mem _ _), ?_⟩
    exact (same w _).trans (congrArg (· + BitVec.ofNat 64 imm.val) (same s _))

end E2E.I128Amodes
