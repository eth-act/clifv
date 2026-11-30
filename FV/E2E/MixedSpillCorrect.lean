import FV.E2E.MixedSpillSource
import FV.E2E.MixedSpillMachine
import FV.E2E.Compose

namespace E2E.MixedSpill
open Backend Backend.Proof
set_option autoImplicit false

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine fa
  result : machine.result = source.result

def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine fa
  if h : machine.result = source.result then some ⟨source, machine, h⟩ else none

/-- The re-laid-out spill area is private. All live caller bytes agree after
    returning, while unused explicit CLIF slots are freed as usual. -/
theorem backend_correct_mixed_spill {f : Clif.Function} {fa : FnAsm} (q : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {env : Clif.Env} {p : Clif.Program}
    {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State} {syms : String → Option Nat}
    (abi : AbiEntry q.machine.bin base ra s) (room : q.machine.size + 16 ≤ (spOf s).toNat)
    (entry : ClifEntry f [⟨.i8, (xreg 0 s).setWidth 8⟩] cs)
    (memory : MemRel (PrivateFrame q.machine.size s) syms
      ((cs.mem.free (cs.frame.slots.map (·.2))).leave) s) :
    ∃ n, let t := runX (ArmStepX X H fa) n s
      let cm := (cs.mem.free (cs.frame.slots.map (·.2))).leave
      Clif.runLoop env p (cs.frame.body.length + 1) cs =
        .returned [⟨.i8, (xreg 0 t).setWidth 8⟩, ⟨.i64, xreg 1 t⟩] cm ∧
      ArmRet ra s t ∧ MemAgree cm t := by
  obtain ⟨n, hret, h0, h1, hmem⟩ := q.machine.run (X := X) (H := H) abi room
  refine ⟨n, ?_, hret, memAgree_of memory hmem⟩
  rw [h0, h1, q.result]
  exact q.source.returns entry env p

end E2E.MixedSpill
