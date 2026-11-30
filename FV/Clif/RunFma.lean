import FV.Clif.Run
import FV.Clif.FSemFma

/-!
# CLIF execution with scalar `fma` NaN sign choices

An execution chooses the sign, if permitted, when the scalar `fma` produces its result.
The ordinary register file binds that concrete result once. All later uses (including bitcasts,
stores and call arguments) read the bits actually bound, not a fresh choice or an equivalence
class. Other instructions, malformed instructions, calls, traps and initialization keep their
`Clif.run` semantics. The deterministic interpreter and its contracts are unchanged.
-/

namespace Clif

/-- The scalar FMA result relation indexed by the CLIF operand/result type. -/
def FSem.FmaResultAt : (ty : Ty) →
    BitVec ty.width → BitVec ty.width → BitVec ty.width → BitVec ty.width → Prop
  | .f32, a, b, c, r => FmaResult .b32 a b c r
  | .f64, a, b, c, r => FmaResult .b64 a b c r
  | _, _, _, _, _ => False

/-- A `step` with the additional scalar `fma` result choice. The scalar rule uses the same
operand lookup and result binding as `step`. -/
inductive StepFma (env : Env) (p : Program) (s : State) : StepResult → Prop
  | deterministic : StepFma env p s (step env p s)
  | scalar {ty : Ty} {x y z dst : ValueId} {rest : List Stmt} {a b c r : BitVec ty.width}
      (body : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
      (operands : s.frame.getMany [x, y, z] = .ok [⟨ty, a⟩, ⟨ty, b⟩, ⟨ty, c⟩])
      (result : FSem.FmaResultAt ty a b c r) :
      StepFma env p s (continueWith s rest [dst] [⟨ty, r⟩] s.mem)

/-- The chosen bits are the actual new SSA binding. All other bindings, memory, and the
caller stack are unchanged. -/
theorem StepFma.scalar_next {env : Env} {p : Program} {s : State}
    {ty : Ty} {x y z dst : ValueId} {rest : List Stmt} {a b c r : BitVec ty.width}
    (body : s.frame.body = ⟨[dst], .float .fma ty [x, y, z]⟩ :: rest)
    (operands : s.frame.getMany [x, y, z] = .ok [⟨ty, a⟩, ⟨ty, b⟩, ⟨ty, c⟩])
    (result : FSem.FmaResultAt ty a b c r) :
    StepFma env p s (.next { s with frame := { s.frame with
      regs := s.frame.regs.set dst ⟨ty, r⟩, body := rest } }) :=
  .scalar body operands result

/-- A non-FMA step cannot change a previously chosen result at the point of use. In particular
it is precisely the ordinary step on the concrete input state. -/
theorem StepFma.eq_step_of_no_fma {env : Env} {p : Program} {s : State} {r : StepResult}
    (h : StepFma env p s r)
    (noFma : ∀ ty x y z, s.frame.body.head?.map (·.inst) ≠ some (.float .fma ty [x, y, z])) :
    r = step env p s := by
  cases h with
  | deterministic => rfl
  | scalar body _ _ => exact False.elim (noFma _ _ _ _ (by rw [body]; rfl))

/-- Bounded runs of `StepFma`, with the same fuel and terminal outcomes as `runLoop`. -/
inductive RunLoopFma (env : Env) (p : Program) : Nat → State → Outcome → Prop
  | outOfFuel (s : State) : RunLoopFma env p 0 s .outOfFuel
  | next {fuel s s' out} (h : StepFma env p s (.next s')) (tail : RunLoopFma env p fuel s' out) :
      RunLoopFma env p (fuel + 1) s out
  | done {fuel s vals mem} (h : StepFma env p s (.done vals mem)) :
      RunLoopFma env p (fuel + 1) s (.returned vals mem)
  | trapped {fuel s code} (h : StepFma env p s (.trapped code)) :
      RunLoopFma env p (fuel + 1) s (.trapped code)
  | stuck {fuel s msg} (h : StepFma env p s (.stuck msg)) :
      RunLoopFma env p (fuel + 1) s (.stuck msg)

/-- The deterministic interpreter chooses one of the permitted runs. -/
theorem runLoopFma_of_runLoop (env : Env) (p : Program) (fuel : Nat) (s : State) :
    RunLoopFma env p fuel s (runLoop env p fuel s) := by
  induction fuel generalizing s with
  | zero => exact .outOfFuel s
  | succ fuel ih =>
    rw [runLoop_succ]
    have hdet : StepFma env p s (step env p s) := .deterministic
    cases h : step env p s <;> rw [h] at hdet
    · exact .next hdet (ih _)
    · exact .done hdet
    · exact .trapped hdet
    · exact .stuck hdet

/-- The outcomes of running an entry from explicit memory, with scalar FMA sign choices. -/
def RunWithFma (env : Env) (p : Program) (f : String) (args : List Val) (mem : Mem)
    (fuel : Nat) (out : Outcome) : Prop :=
  match initState p f args mem with
  | .ok s => RunLoopFma env p fuel s out
  | .trap code => out = .trapped code
  | .stuck msg => out = .stuck msg

/-- The outcomes of running an entry from the program image, with scalar FMA sign choices. -/
def RunFma (env : Env) (p : Program) (f : String) (args : List Val) (fuel : Nat)
    (out : Outcome) : Prop :=
  match p.initMem with
  | .ok mem => RunWithFma env p f args mem fuel out
  | .trap code => out = .trapped code
  | .stuck msg => out = .stuck msg

theorem runWithFma_of_runWith (env : Env) (p : Program) (f : String) (args : List Val) (mem : Mem)
    (fuel : Nat) : RunWithFma env p f args mem fuel (runWith env p f args mem fuel) := by
  cases h : initState p f args mem <;> simp [RunWithFma, runWith, h, runLoopFma_of_runLoop]

theorem runFma_of_run (env : Env) (p : Program) (f : String) (args : List Val) (fuel : Nat) :
    RunFma env p f args fuel (run env p f args fuel) := by
  cases h : p.initMem <;> simp [RunFma, run, h, runWithFma_of_runWith]

end Clif
