import FV.E2E.I128CondArm
import FV.E2E.I128CountOps

namespace E2E.I128WideUnary
open Backend Backend.Proof

def clearHi : Insn := .movWide .movZ true (.x 1) ⟨0, 0⟩

theorem clearHi_steps (e : Env) (s : Arm.ArmState) :
    StepsOk e [.ins clearHi] s (I128Cond.put 1 0 s) := by
  obtain ⟨_, hi, he⟩ := (I128Count.Instr.zero 1).exec e s
  apply I128Cond.ins_put hi
  exact he.trans (Arm.w_of_w_commute (by decide : Arm.StateField.PC ≠ .GPR 1#5))

end E2E.I128WideUnary
