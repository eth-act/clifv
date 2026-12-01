import FV.Backend.Proof.IselFloatSelect
import FV.Backend.Proof.NativeQSelect

namespace E2E

open Backend Backend.Proof

set_option autoImplicit false

/-- The scalar semantics is unchanged outside the native Q select. -/
def withQSelect (base : Sem) : Sem
  | .vecCSel d n m c, us, w => qSelectSem (.vecCSel d n m c) us w
  | i, us, w => base i us w

/-- Dispatch the internal branch diamond through its branch-aware runner. -/
def execWithQSelect (ctx : FnCtx) (env : Env) : MInst → Arm.ArmState → Option Arm.ArmState
  | .vecCSel d n m c => execQSelectInst env (.vecCSel d n m c)
  | i => execMInst ctx env i

theorem withQSelect_refines_q (F : BitVec 64 → Prop) (base : Sem) :
    QSelectRefines F (withQSelect base) := by
  intro d n m ca cb c a b w
  exact ⟨w, rfl, SameWorld.refl _ _⟩

theorem withQSelect_refines {F : BitVec 64 → Prop} {base : Sem} (hbase : Refines F base) :
    Refines F (withQSelect base) := by
  intro i us w outs w' ctl h
  cases i
  all_goals first | exact hbase _ _ _ _ _ h | simp [ispec, ispecFP] at h

theorem os_withQSelect (F : BitVec 64 → Prop) (ctx : FnCtx) (env : Env) (base : Sem)
    (d n m : Nat) (c : Cond) :
    OperandsSound F (execWithQSelect ctx env) (withQSelect base)
      (.vecCSel (.vreg d .float) (.vreg n .float) (.vreg m .float) c) := by
  intro check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  obtain ⟨t, he, hW, hF, hD, hO, hC⟩ := os_qSelect F env d n m c
    check wh ops regs i' s w outs w' hops hst hasg hw ha herr hsem
  refine ⟨t, ?_, hW, hF, hD, hO, hC⟩
  cases i'
  all_goals first | exact he | simp [execQSelectInst] at he

end E2E
