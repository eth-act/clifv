import FV.E2E.HalfwordPlanSource
import FV.E2E.HalfwordPlanMachine
import FV.E2E.HalfwordPlanReads
import FV.E2E.Main

namespace E2E.HalfwordPlan
open Backend Backend.Proof
set_option autoImplicit false

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  machine : Machine source.plan fa
  sum : machine.result.reads.mergeSort = source.plan.result.reads.mergeSort

/-- Bind the original CLIF and the actual laid-out code to the same ordered list
    of reads. Only the order of pure additions is immaterial. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let source ← checkSource f
  let machine ← checkMachine source.plan fa
  if h : machine.result.reads.mergeSort = source.plan.result.reads.mergeSort then
    some ⟨source, machine, h⟩
  else none

private theorem readAll_eq {F : BitVec 64 → Prop} {syms : String → Option Nat}
    {m : Clif.Mem} {s : Arm.ArmState} (memory : MemRel F syms m s)
    (addr : Int → BitVec 64) (offs : List Int) {reads : List (BitVec 16)}
    (h : offs.mapM (fun off => m.load {} (addr off).toNat 2 16) = .ok reads) :
    offs.map (fun off => Arm.read_mem_bytes 2 (addr off) s) = reads := by
  induction offs generalizing reads with
  | nil => simpa using h
  | cons off tail ih =>
    simp only [List.mapM_cons] at h
    obtain ⟨v, hv, h⟩ := res_bind_eq_ok h
    obtain ⟨rest, hrest, h⟩ := res_bind_eq_ok h
    have eq : v :: rest = reads := Clif.Res.ok.inj h
    rw [← eq, List.map_cons, read_eq memory hv, ih hrest]

/-- On returning source executions the checked machine code returns the same
    i32, preserves the calling convention, and leaves live memory unchanged.
    The check additionally binds each ordered read to its own heap trap site. -/
theorem backend_correct_halfword_plan {f : Clif.Function} {fa : FnAsm} (q : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {env : Clif.Env} {p : Clif.Program}
    {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    {F : BitVec 64 → Prop} {syms : String → Option Nat}
    (abi : AbiEntry q.machine.bin base ra s)
    (entry : ClifEntry f [⟨.i64, xreg 0 s⟩, ⟨.i32, (xreg 1 s).setWidth 32⟩] cs)
    (memory : MemRel F syms cs.mem s)
    {fuel : Nat} {vals : List Clif.Val} {cm : Clif.Mem}
    (returned : Clif.runLoop env p fuel cs = .returned vals cm) :
    ∃ n, let t := runX (ArmStepX X H fa) n s
      ArmRet ra s t ∧ vals = [⟨.i32, (xreg 0 t).setWidth 32⟩] ∧ MemAgree cm t := by
  have outcome := q.source.run entry env p fuel
  rw [returned] at outcome
  obtain ⟨reads, hreads, hvals, rfl⟩ := outcome
  obtain ⟨n, hret, hmem, _, hout⟩ := q.machine.run (X := X) (H := H) abi
  have hraw := readAll_eq memory (q.source.plan.address (xreg 0 s) ((xreg 1 s).setWidth 32))
    q.source.plan.offsets hreads
  rw [hraw, Sum.eval_eq_of_sorted_reads q.sum reads] at hout
  refine ⟨n, hret, ?_, memAgree_of (memRel_leave memory) ?_⟩
  · rw [hvals, hout]
  · intro a _
    exact congrFun hmem a

end E2E.HalfwordPlan
