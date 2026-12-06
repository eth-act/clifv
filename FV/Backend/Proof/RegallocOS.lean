import FV.Backend.Proof.RegallocInstsInt
import FV.Backend.Proof.RegallocInstsIntMove
import FV.Backend.Proof.RegallocInstsIntCond
import FV.Backend.Proof.RegallocInstsIntShift
import FV.Backend.Proof.RegallocInstsIntLogic
import FV.Backend.Proof.RegallocInstsIntImmShift
import FV.Backend.Proof.RegallocInstsIntRegShift
import FV.Backend.Proof.RegallocInstsZR
import FV.Backend.Proof.RegallocInstsZRLogic
import FV.Backend.Proof.RegallocInstsZRShift
import FV.Backend.Proof.RegallocInstsZRShiftRn
import FV.Backend.Proof.RegallocInstsZRRm
import FV.Backend.Proof.RegallocInstsFP

/-!
# `OperandsSound` for every straight-line instruction form (M6 proof)

`os_of_corr` applied to the `Corr` theorems of the `RegallocInstsInt` (integer forms),
`RegallocInstsZR` (zero-register operands), and `RegallocInstsFP` (float/vector) families.
-/

namespace Backend.Proof

open Backend

/-! ## `OperandsSound` -/

/-- `MInst.assign` of a form with `k` vreg operands, by destructuring the allocation. -/
syntax "assign_tac" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| assign_tac) => `(tactic| (intro regs h; first
    | (obtain ⟨_, _, _, _, rfl⟩ := regs4 (by simpa using h); rfl)
    | (obtain ⟨_, _, _, rfl⟩ := regs3 (by simpa using h); rfl)
    | (obtain ⟨_, _, rfl⟩ := regs2 (by simpa using h); rfl)
    | (obtain ⟨_, rfl⟩ := regs1 (by simpa using h); rfl)))

variable (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (X : ExtSem)

theorem os_aluRRR (op : ALUOp) (sz : OperandSize) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRR op sz (.vreg d .int) (.vreg n .int) (.vreg m .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRR F ctx env op sz d n m)

theorem os_aluRRRR (op : ALUOp3) (sz : OperandSize) (d n m a : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRR op sz (.vreg d .int) (.vreg n .int) (.vreg m .int) (.vreg a .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRR F ctx env op sz d n m a)

theorem os_aluRRImm12 (op : ALUOp) (sz : OperandSize) (d n : Nat) (imm : Imm12) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRImm12 op sz (.vreg d .int) (.vreg n .int) imm) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRImm12 F ctx env op sz d n imm)

theorem os_aluRRImmLogic (op : ALUOp) (sz : OperandSize) (imm : ImmLogic)
    (hop : (logicOpOk op && logicImmOk op sz imm) = true) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRImmLogic op sz (.vreg d .int) (.vreg n .int) imm) :=
  os_of_corr rfl _ (by assign_tac) hop rfl rfl (corr_aluRRImmLogic F ctx env op sz d n imm)

theorem os_aluRRImmShift (op : ALUOp) (hop : shiftOpOk op = true) (sz : OperandSize) (d n amt : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRImmShift op sz (.vreg d .int) (.vreg n .int) amt) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRImmShift F ctx env op sz d n amt)

theorem os_aluRRRShift (op : ALUOp) (sz : OperandSize) (d n m : Nat) (sh : ShiftOpAndAmt) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRShift op sz (.vreg d .int) (.vreg n .int) (.vreg m .int) sh) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRShift F ctx env op sz d n m sh)

theorem os_aluRRRExtend (op : ALUOp) (sz : OperandSize) (d n m : Nat) (e : ExtendOp) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRExtend op sz (.vreg d .int) (.vreg n .int) (.vreg m .int) e) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRExtend F ctx env op sz d n m e)

theorem os_bitRR (op : BitOp) (sz : OperandSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.bitRR op sz (.vreg d .int) (.vreg n .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_bitRR F ctx env op sz d n)

theorem os_mov (sz : OperandSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.mov sz (.vreg d .int) (.vreg n .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_mov F ctx env sz d n)

theorem os_movWide (op : MoveWideOp) (imm : MoveWideConst) (sz : OperandSize) (d : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.movWide op (.vreg d .int) imm sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_movWide F ctx env op imm sz d)

theorem os_movK (imm : MoveWideConst) (sz : OperandSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.movK (.vreg d .int) (.vreg n .int) imm sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_movK F ctx env imm sz n d)

theorem os_extend (signed : Bool) (fromBits toBits d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.extend (.vreg d .int) (.vreg n .int) signed fromBits toBits) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_extend F ctx env signed fromBits toBits d n)

theorem os_bitfieldMove (sz : OperandSize) (op : BfmOp) (d n immr imms : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.bitfieldMove sz op (.vreg d .int) (.vreg n .int) immr imms) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_bitfieldMove F ctx env sz op d n immr imms)

theorem os_cset (c : Cond) (d : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.cset (.vreg d .int) c) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_cset F ctx env c d)

theorem os_csel (c : Cond) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.csel (.vreg d .int) (.vreg n .int) (.vreg m .int) c) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_csel F ctx env c d n m)

theorem os_ccmp (sz : OperandSize) (nzcv : NZCV) (c : Cond) (n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.ccmp sz (.vreg n .int) (.vreg m .int) nzcv c) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_ccmp F ctx env sz nzcv c n m)

theorem os_ccmpImm (sz : OperandSize) (imm : Nat) (nzcv : NZCV) (c : Cond) (n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.ccmpImm sz (.vreg n .int) imm nzcv c) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_ccmpImm F ctx env sz imm nzcv c n)


theorem os_aluRRR_rnZ (op : ALUOp) (sz : OperandSize) (d m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRR op sz (.vreg d .int) .xzr (.vreg m .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRR_rnZ F ctx env op sz d m)

theorem os_aluRRR_rdZ (op : ALUOp) (sz : OperandSize) (n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRR op sz .xzr (.vreg n .int) (.vreg m .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRR_rdZ F ctx env op sz n m)

theorem os_aluRRImm12_rdZ (op : ALUOp) (hop : (op == .addS || op == .subS) = true) (sz : OperandSize)
    (n : Nat) (imm : Imm12) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRImm12 op sz .xzr (.vreg n .int) imm) :=
  os_of_corr rfl _ (by assign_tac) (by simp [FormOk, hop]) rfl rfl
    (corr_aluRRImm12_rdZ F ctx env op sz n imm)

theorem os_aluRRImmLogic_rdZ (op : ALUOp) (sz : OperandSize) (imm : ImmLogic)
    (hop : ((op == .andS) && logicImmOk op sz imm) = true) (n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRImmLogic op sz .xzr (.vreg n .int) imm) :=
  os_of_corr rfl _ (by assign_tac) hop rfl rfl (corr_aluRRImmLogic_rdZ F ctx env op sz n imm)

theorem os_aluRRImmLogic_rnZ (op : ALUOp) (sz : OperandSize) (imm : ImmLogic)
    (hop : (logicOpOk op && logicImmOk op sz imm) = true) (d : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRImmLogic op sz (.vreg d .int) .xzr imm) :=
  os_of_corr rfl _ (by assign_tac) hop rfl rfl (corr_aluRRImmLogic_rnZ F ctx env op sz d imm)

theorem os_aluRRRShift_rdZ (op : ALUOp) (sz : OperandSize) (n m : Nat) (sh : ShiftOpAndAmt) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRShift op sz .xzr (.vreg n .int) (.vreg m .int) sh) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRShift_rdZ F ctx env op sz n m sh)

theorem os_aluRRRShift_rnZ (op : ALUOp) (sz : OperandSize) (d m : Nat) (sh : ShiftOpAndAmt) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRShift op sz (.vreg d .int) .xzr (.vreg m .int) sh) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRShift_rnZ F ctx env op sz d m sh)

theorem os_aluRRRExtend_rdZ (op : ALUOp) (hop : (op == .addS || op == .subS) = true)
    (sz : OperandSize) (n m : Nat) (e : ExtendOp) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRExtend op sz .xzr (.vreg n .int) (.vreg m .int) e) :=
  os_of_corr rfl _ (by assign_tac) (by simp [FormOk, hop]) rfl rfl
    (corr_aluRRRExtend_rdZ F ctx env op sz n m e)

theorem os_aluRRRR_raZ (op : ALUOp3) (sz : OperandSize) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.aluRRRR op sz (.vreg d .int) (.vreg n .int) (.vreg m .int) .xzr) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRRR_raZ F ctx env op sz d n m)

theorem os_aluRRR_rmZ (op : ALUOp) (sz : OperandSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRR op sz (.vreg d .int) (.vreg n .int) .xzr) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRR_rmZ F ctx env op sz d n)

theorem os_aluRRR_rdZ_rmZ (op : ALUOp) (sz : OperandSize) (n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.aluRRR op sz .xzr (.vreg n .int) .xzr) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_aluRRR_rdZ_rmZ F ctx env op sz n)

theorem os_movToFpu (sz : ScalarSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.movToFpu (.vreg d .float) (.vreg n .int) sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_movToFpu F ctx env sz d n)

theorem os_movFromVec (idx : Nat) (sz : ScalarSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.movFromVec (.vreg d .int) (.vreg n .float) idx sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_movFromVec F ctx env idx sz d n)

theorem os_vecMisc (op : VecMisc2) (sz : VectorSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.vecMisc op (.vreg d .float) (.vreg n .float) sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_vecMisc F ctx env op sz d n)

theorem os_vecLanes (op : VecLanesOp) (sz : VectorSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.vecLanes op (.vreg d .float) (.vreg n .float) sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_vecLanes F ctx env op sz d n)

theorem os_vecRRR (op : VecALUOp) (sz : VectorSize) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.vecRRR op (.vreg d .float) (.vreg n .float) (.vreg m .float) sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_vecRRR F ctx env op sz d n m)

theorem os_fpuCSel (sz : ScalarSize) (c : Cond) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuCSel sz (.vreg d .float) (.vreg n .float) (.vreg m .float) c) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuCSel F ctx env sz c d n m)

theorem os_fpuMoveFPImm (imm : ASIMDFPModImm) (sz : ScalarSize) (d : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.fpuMoveFPImm (.vreg d .float) imm sz) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuMoveFPImm F ctx env imm sz d)

theorem os_vecDupImm (imm : ASIMDMovModImm) (inv : Bool) (sz : VectorSize) (d : Nat)
    (h : (!inv && imm.shift == 0 && !imm.shiftOnes && !imm.is64) = true) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.vecDupImm (.vreg d .float) imm inv sz) :=
  os_of_corr rfl _ (by assign_tac) h rfl rfl (corr_vecDupImm F ctx env imm inv sz d)

theorem os_fpuRRR (op : FPUOp2) (sz : ScalarSize) (d n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRRR op sz (.vreg d .float) (.vreg n .float) (.vreg m .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRRR F ctx env op sz d n m)

theorem os_fpuRR (op : FPUOp1) (sz : ScalarSize) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRR op sz (.vreg d .float) (.vreg n .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRR F ctx env op sz d n)

theorem os_fpuCmp (sz : ScalarSize) (n m : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.fpuCmp sz (.vreg n .float) (.vreg m .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuCmp F ctx env sz n m)

theorem os_fpuToInt (op : FpuToIntOp) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.fpuToInt op (.vreg d .int) (.vreg n .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuToInt F ctx env op d n)

theorem os_intToFpu (op : IntToFpuOp) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X) (.intToFpu op (.vreg d .float) (.vreg n .int)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_intToFpu F ctx env op d n)
theorem os_fpuRound (op : FpuRoundMode) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRound op (.vreg d .float) (.vreg n .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRound F ctx env op d n)
theorem os_fpuRRI (op : FPUOpRI) (d n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRRI op (.vreg d .float) (.vreg n .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRRI F ctx env op d n)
theorem os_fpuRRIMod (op : FPUOpRIMod) (d i n : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRRIMod op (.vreg d .float) (.vreg i .float) (.vreg n .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRRIMod F ctx env op d i n)
theorem os_fpuRRRR (op : FPUOp3) (sz : ScalarSize) (d n m a : Nat) :
    OperandsSound F (execMInst ctx env) (csem F ctx X)
      (.fpuRRRR op sz (.vreg d .float) (.vreg n .float) (.vreg m .float) (.vreg a .float)) :=
  os_of_corr rfl _ (by assign_tac) (by fo_tac) rfl rfl (corr_fpuRRRR F ctx env op sz d n m a)

end Backend.Proof
