import FV.E2E.PreserveAllSource
import FV.E2E.PreserveAllMachine
import FV.E2E.Main

namespace E2E.PreserveAll
open Backend Backend.Proof
set_option autoImplicit false

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine source.calls fa

/-- Check the original resolved signatures and the actual laid-out call sequence.
    The certificate never derives preservation from the allocation. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine source.calls fa
  pure ⟨source, machine⟩


private theorem frameMemory (frame : BitVec 64) (syms : String → Option Nat) :
    MemoryRel frame (MemRel (PrivateFrame frame) syms) := by
  intro m s t outside h
  refine ⟨?_, h.valid, h.symbols⟩
  intro a b valid byte
  have notPrivate := (h.valid a 1 valid).2 0 (by decide)
  simp only [Nat.add_zero] at notPrivate
  simpa only [Arm.read_mem, Arm.read_store, outside _ notPrivate] using h.bytes a b valid byte

/-- Ordinary PreserveAll calls implement the resolved source calls in order.
The external relation, not the allocator, supplies the preservation guarantee;
it also relates the effects on live memory without assuming that it stays unchanged. -/
theorem backend_correct_preserve_all {f : Clif.Function} {fa : FnAsm} (q : Checked f fa)
    {env : Clif.Env} {p : Clif.Program} {X : ExtSem} {H : ArmHooks}
    {base ra : BitVec 64} {s : Arm.ArmState} {mem post : Clif.Mem}
    {syms : String → Option Nat} {vals : List Clif.Val} {fuel : Nat}
    (abi : AbiEntry q.machine.bin base ra s) (found : p.func? f.name = some f)
    (external : ExternalAt p (xreg 0 s) (Clif.enterSlots f mem).2)
    (stable : ∀ {arity before after}, ExternalAt p (xreg 0 s) before →
      Clif.callExternAt env p before (calleeSig arity) (xreg 0 s).toNat
        (List.replicate arity ⟨.i64, xreg 0 s⟩) = .ok ([], after) →
      ExternalAt p (xreg 0 s) after)
    (related : MemRel (PrivateFrame (spOf s - 16#64)) syms (Clif.enterSlots f mem).2 s)
    (bridge : ExternalCalls env p X H (MemRel (PrivateFrame (spOf s - 16#64)) syms)
      (spOf s - 16#64) (xreg 0 s))
    (run : Clif.runWith env p f.name [⟨.i64, xreg 0 s⟩] mem fuel = .returned vals post) :
    ∃ n, let t := runX (ArmStepX X H fa) n s
      vals = [] ∧ ArmRet ra s t ∧ MemAgree post t := by
  obtain ⟨final, trace, rfl, rfl⟩ := q.source.trace_of_run found external stable run
  obtain ⟨n, hret, hmem⟩ := q.machine.run abi trace (frameMemory _ _) bridge related
  exact ⟨n, rfl, hret, memAgree_of (memRel_leave hmem) (fun _ _ => rfl)⟩

end E2E.PreserveAll
