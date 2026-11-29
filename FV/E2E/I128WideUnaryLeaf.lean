import FV.E2E.I128WideUnarySource
import FV.E2E.I128ClsArm
import FV.E2E.I128PopcntArm

namespace E2E.I128WideUnary
open Backend Backend.Proof

def Kind.code : Kind → List Line
  | .signCount => clsBody
  | .population => popBody

private theorem Kind.lines (k : Kind) : ∀ ln ∈ k.code, ∃ i tr, ln = .ins i tr ∧ i.hooked = false := by
  intro ln h
  cases k with
  | signCount =>
    simp only [Kind.code, clsBody, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h <;> subst ln <;> exact ⟨_, _, rfl, rfl⟩
  | population =>
    simp only [Kind.code, popBody, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> subst ln <;> exact ⟨_, _, rfl, rfl⟩

private theorem Kind.steps (k : Kind) (env : Env) (s : Arm.ArmState) :
    ∃ t, StepsOk env k.code s t ∧ I128Cmp.KeepsAbi s t ∧ I128Count.argument t = result k s := by
  cases k with
  | signCount =>
    obtain ⟨t, hs, hk, hv⟩ := clsBody_steps env s
    exact ⟨t, hs, hk, congrArg (fun x : BitVec 128 => (⟨.i128, x⟩ : Clif.Val)) hv⟩
  | population =>
    obtain ⟨t, hs, hk, hv⟩ := popBody_steps env s
    exact ⟨t, hs, hk, congrArg (fun x : BitVec 128 => (⟨.i128, x⟩ : Clif.Val)) hv⟩

structure Checked (f : Clif.Function) (fa : FnAsm) where
  source : Source f
  entry : Lbl
  bin : FnBin
  shape : fa.lines.toList = .label entry :: (source.kind.code ++ [.ins .ret])
  layout : fa.layout = .ok bin
  relocs : bin.relocs = []
  traps : bin.traps = []

/-- Match the full emitted native sequence, including SIMD arrangement and lane indices. -/
def check (f : Clif.Function) (fa : FnAsm) : Option (Checked f fa) := do
  let a ← checkSource f
  let .label l :: _ := fa.lines.toList | none
  if h : fa.lines.toList = .label l :: (a.kind.code ++ [.ins .ret]) then
    match hb : fa.layout with
    | .ok b => if hs : b.relocs = [] ∧ b.traps = [] then some ⟨a, l, b, h, hb, hs.1, hs.2⟩ else none
    | .error _ => none
  else none

theorem backend_correct_i128_wide_unary {f : Clif.Function} {fa : FnAsm} (a : Checked f fa)
    {X : ExtSem} {H : ArmHooks} {base ra : BitVec 64} {s : Arm.ArmState} {cs : Clif.State}
    (entry : AbiEntry a.bin base ra s) (entered : ClifEntry f [I128Count.argument s] cs)
    (memory : MemAgree cs.mem s) (env : Clif.Env) (p : Clif.Program) (fuel : Nat) :
    let final := runX (ArmStepX X H fa) (a.source.kind.code.length + 1) s
    Clif.runLoop env p (fuel + 2) cs = .returned [I128Count.argument final] cs.mem.leave ∧
      ArmRet ra s final ∧ final.mem = s.mem ∧ final.program = s.program ∧ MemAgree cs.mem.leave final := by
  dsimp only
  obtain ⟨ret, mem, program, bits⟩ := I128Cmp.leaf_run_abi (X := X) (H := H) (labels := [])
    a.layout (by simpa using a.shape) entry a.source.kind.lines
    (fun env => a.source.kind.steps env s) (good := fun t => I128Count.argument t = result a.source.kind s)
    (fun _ h => by simpa [I128Count.argument, xreg, Arm.r_of_w_different] using h)
  rw [bits]
  refine ⟨a.source.run entered env p fuel, ret, mem, program, ?_⟩
  intro addr val hv hb
  simp only [Clif.Mem.leave_valid, Clif.Mem.leave_bytes] at hv hb
  simpa only [Arm.read_mem, Arm.read_store, mem] using memory addr val hv hb

end E2E.I128WideUnary
