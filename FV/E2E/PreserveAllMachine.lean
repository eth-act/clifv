import FV.E2E.PreserveAllMachineCore
import FV.E2E.PreserveAllSource

namespace E2E.PreserveAll
open Backend Backend.Proof
set_option autoImplicit false

/-- The normal result of the resolved source call; no result registers are defined. -/
def ExternalTransition (env : Clif.Env) (p : Clif.Program) (addr : BitVec 64)
    (arity : Nat) (before after : Clif.Mem) : Prop :=
  ExternalAt p addr before ∧
    Clif.callExternAt env p before (calleeSig arity) addr.toNat
      (List.replicate arity ⟨.i64, addr⟩) = .ok ([], after)

/-- The ordinary indirect external-call contract at this caller's active frame. It relates the
actual resolved CLIF transition to `ExtSem.call none` and to the modeled `ArmHooks.call none`.
The hook returns after BLR, preserves the promised registers, SP, program and saved frame, and
matches the external world's memory outside that frame. -/
abbrev ExternalCalls (env : Clif.Env) (p : Clif.Program) (X : ExtSem) (H : ArmHooks)
    (MR : Clif.Mem → Arm.ArmState → Prop) (frame addr : BitVec 64) : Prop :=
  CallBridge X H MR frame addr (ExternalTransition env p addr)

private theorem CallTrace.chain {env : Clif.Env} {p : Clif.Program} {addr : BitVec 64}
    {calls : List Nat} {before after : Clif.Mem} (trace : CallTrace env p addr calls before after) :
    CallChain (ExternalTransition env p addr) calls before after := by
  induction trace with
  | nil => rfl
  | cons external call _ ih => exact ⟨_, ⟨external, call⟩, ih⟩

/-- The checked machine returns normally with the same effects as the ordered ordinary source
calls. Non-private memory is allowed to change at each call. -/
theorem Machine.run {calls : List Nat} {fa : FnAsm} (machine : Machine calls fa)
    {env : Clif.Env} {p : Clif.Program} {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64}
    {s : Arm.ArmState} {MR : Clif.Mem → Arm.ArmState → Prop} {before after : Clif.Mem}
    (abi : AbiEntry machine.bin base ra s) (trace : CallTrace env p (xreg 0 s) calls before after)
    (memory : MemoryRel (spOf s - 16#64) MR)
    (bridge : ExternalCalls env p X H MR (spOf s - 16#64) (xreg 0 s)) (related : MR before s) :
    ∃ n, ArmRet ra s (runX (ArmStepX X H fa) n s) ∧ MR after (runX (ArmStepX X H fa) n s) :=
  machine.runChain abi trace.chain memory bridge related

end E2E.PreserveAll
