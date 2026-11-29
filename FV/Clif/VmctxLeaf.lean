import FV.Clif.Run

/-!
# Normalize unused `vmctx` declarations at a leaf entry

The accepted leaf has one block ending in `return`. Its body contains no calls and reads no
`gvN` declarations. Erasing the unused `vmctx`/`load` declarations therefore removes no memory
access, and marking a `vmctx` parameter `normal` changes neither its value nor its type. This is
an entry transformation, not a rewrite of a program's indirect-call signature matching.
-/

namespace Clif.VmctxLeaf

/-- Only the parameter purpose changes; the parameter's value, type and extension are retained. -/
def param (p : AbiParam) : AbiParam :=
  if p.purpose == .vmctx then { p with purpose := .normal } else p

@[simp] theorem param_ty (p : AbiParam) : (param p).ty = p.ty := by
  unfold param; split <;> rfl

@[simp] theorem param_sret (p : AbiParam) : ((param p).purpose == .sret) = (p.purpose == .sret) := by
  cases p with
  | mk ty ext purpose => cases purpose <;> rfl

/-- The signature at a normalized leaf's entry. Call-site signatures are not rewritten. -/
def signature (sig : Signature) : Signature :=
  { sig with params := sig.params.map param }

@[simp] theorem paramTys (sig : Signature) : (signature sig).params.map (·.ty) =
    sig.params.map (·.ty) := by
  simp [signature, List.map_map, Function.comp_def]

/-- The metadata-only rewrite. Use `normalize?` to apply it. -/
def normalize (f : Function) : Function :=
  { f with sig := signature f.sig, globals := [] }

private def declOk : GlobalValue → Bool
  | .vmctx | .load .. => true
  | _ => false

/-- A statement that neither enters a callee nor looks up a global declaration. -/
def instOk : Inst → Bool
  | .call .. | .callIndirect .. | .symbolValue .. | .tlsValue .. => false
  | _ => true

/-- The rewrite is needed, and is restricted to leaves with no use of the declarations. -/
def eligible (f : Function) : Bool :=
  (f.sig.params.any (·.purpose == .vmctx) || !f.globals.isEmpty) &&
    f.globals.all (declOk ·.2) &&
    match f.blocks with
    | [b] => (b.term matches .ret _) && b.body.all (instOk ·.inst)
    | _ => false

def normalize? (f : Function) : Option Function := if eligible f then some (normalize f) else none

theorem normalized_of_check {f g : Function} (h : normalize? f = some g) : g = normalize f := by
  unfold normalize? at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- The checked leaf has exactly the same body and return as its normalization. -/
theorem leaf_of_check {f g : Function} (h : normalize? f = some g) :
    ∃ b xs, f.blocks = [b] ∧ b.term = .ret xs ∧ b.body.all (instOk ·.inst) = true := by
  have ok : eligible f = true := by
    unfold normalize? at h
    split at h
    · assumption
    · cases h
  simp only [eligible, Bool.and_eq_true] at ok
  have hb := ok.2
  cases hbs : f.blocks with
  | nil => simp [hbs] at hb
  | cons b bs =>
    cases bs with
    | cons _ _ => simp [hbs] at hb
    | nil =>
      cases ht : b.term <;> simp [hbs, ht] at hb
      exact ⟨b, _, rfl, ht, List.all_eq_true.mpr hb⟩

/-- The same source state at the same point, with the running function's metadata replaced. -/
def withFunction (s : State) (f : Function) : State := { s with frame := { s.frame with func := f } }

private theorem getMany_withFunc (fr : Frame) (f : Function) (xs : List ValueId) :
    ({ fr with func := f } : Frame).getMany xs = fr.getMany xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Frame.getMany, ih]; rfl

private theorem evalInst_normalize (fr : Frame) (m : Mem) {i : Inst} (hi : instOk i = true) :
    evalInst { fr with func := normalize fr.func } m i = evalInst fr m i := by
  cases i <;> first | rfl | exact Bool.noConfusion hi | simp only [evalInst, getMany_withFunc]

private theorem step_cons {env : Env} {p : Program} {s : State} {st : Stmt} {rest : List Stmt}
    (hb : s.frame.body = st :: rest) (hi : instOk st.inst = true) :
    step env p (withFunction s (normalize s.frame.func)) =
      (match step env p s with
       | .next t => .next (withFunction t (normalize t.frame.func))
       | r => r) ∧
    (∀ t, step env p s = .next t →
      t.frame.body = rest ∧ t.frame.term = s.frame.term ∧ t.callers = s.callers) := by
  have hc : ∀ fn args, st.inst ≠ .call fn args := fun _ _ h => by rw [h] at hi; cases hi
  have hci : ∀ sig callee args, st.inst ≠ .callIndirect sig callee args :=
    fun _ _ _ h => by rw [h] at hi; cases hi
  rw [step_inst env p s st rest hb hc hci,
    step_inst env p _ st rest (show (withFunction s (normalize s.frame.func)).frame.body = _ from hb) hc hci]
  rw [show evalInst (withFunction s (normalize s.frame.func)).frame
    (withFunction s (normalize s.frame.func)).mem st.inst = _ from
    evalInst_normalize s.frame s.mem hi]
  cases evalInst s.frame s.mem st.inst with
  | trap c => exact ⟨rfl, fun _ h => by cases h⟩
  | stuck m => exact ⟨rfl, fun _ h => by cases h⟩
  | ok r =>
    obtain ⟨vs, m⟩ := r
    simp only [StepResult.ofRes_ok]
    change continueWith (withFunction s (normalize s.frame.func)) rest st.results vs m = _ ∧ _
    unfold continueWith
    cases hr : s.frame.regs.setMany st.results vs with
    | none => simp [withFunction, hr]
    | some regs =>
      simp only [withFunction, hr, StepResult.next.injEq]
      exact ⟨trivial, fun _ h => by cases h; exact ⟨rfl, rfl, rfl⟩⟩

private theorem step_ret {env : Env} {p : Program} {s : State} {xs : List ValueId}
    (hb : s.frame.body = []) (ht : s.frame.term = .ret xs) :
    step env p (withFunction s (normalize s.frame.func)) = step env p s := by
  rw [step_term env p s hb, step_term env p _ (show
    (withFunction s (normalize s.frame.func)).frame.body = [] from hb)]
  have htn : (withFunction s (normalize s.frame.func)).frame.term = .ret xs := ht
  simp only [ht, htn, stepTerm]
  rw [show (withFunction s (normalize s.frame.func)).frame.getMany xs = s.frame.getMany xs from
    getMany_withFunc s.frame (normalize s.frame.func) xs]
  rfl

private theorem runLoop_normalize (env : Env) (p : Program) (fuel : Nat) (s : State)
    (hb : s.frame.body.all (instOk ·.inst) = true) {xs : List ValueId}
    (ht : s.frame.term = .ret xs) :
    runLoop env p fuel (withFunction s (normalize s.frame.func)) = runLoop env p fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [runLoop_succ, runLoop_succ]
    cases hs : s.frame.body with
    | nil => rw [step_ret hs ht]
    | cons st rest =>
      rw [hs, List.all_cons, Bool.and_eq_true] at hb
      obtain ⟨hstep, hnext⟩ := step_cons (env := env) (p := p) hs hb.1
      rw [hstep]
      cases h : step env p s with
      | next t =>
        obtain ⟨hbody, hterm, -⟩ := hnext t h
        exact ih t (hbody ▸ hb.2) (hterm.trans ht)
      | done vs m => rfl
      | trapped c => rfl
      | stuck m => rfl

/-- Same returns, memory, traps, stuck reason and fuel behavior from the original leaf entry.
The surrounding program `p` remains unmodified. -/
theorem runLoop_eq_of_check {f g : Function} (h : normalize? f = some g)
    (env : Env) (p : Program) (fuel : Nat) (s : State) (hf : s.frame.func = f)
    (hentry : ∃ b, f.entry? = some b ∧ s.frame.body = b.body ∧ s.frame.term = b.term) :
    runLoop env p fuel (withFunction s g) = runLoop env p fuel s := by
  obtain ⟨b, xs, hbs, hret, hsafe⟩ := leaf_of_check h
  obtain ⟨b', hbe, hb, ht⟩ := hentry
  have he : f.entry? = some b := by simp [Function.entry?, hbs]
  rw [he] at hbe
  cases hbe
  rw [normalized_of_check h, ← hf]
  exact runLoop_normalize env p fuel s (hb ▸ hsafe) (ht.trans hret)

/-- Reachable shape from the entry of a checked leaf: no suspended caller, a safe body
suffix and the original return terminator. -/
def ClosedFrame (s : State) : Prop :=
  s.callers = [] ∧ s.frame.body.all (instOk ·.inst) = true ∧
    ∃ xs, s.frame.term = .ret xs

/-- Checked leaf steps correspond exactly, staying inside the leaf until it returns. -/
theorem step_closed {env : Env} {p : Program} {s : State} (h : ClosedFrame s) :
    step env p (withFunction s (normalize s.frame.func)) =
      (match step env p s with
       | .next t => .next (withFunction t (normalize t.frame.func))
       | r => r) ∧
    (∀ t, step env p s = .next t → ClosedFrame t) := by
  obtain ⟨hc, hb, xs, ht⟩ := h
  cases hs : s.frame.body with
  | nil =>
    have hdone : ∀ t, step env p s ≠ .next t := by
      intro t hn
      rw [step_term env p s hs, ht, stepTerm] at hn
      cases hv : s.frame.getMany xs with
      | trap c => rw [hv] at hn; cases hn
      | stuck m => rw [hv] at hn; cases hn
      | ok vs =>
        rw [hv, StepResult.ofRes_ok] at hn
        unfold returnValues at hn
        cases hh : checkTys s!"return values of %{s.frame.func.name}" vs
            (AbiParam.tys s.frame.func.sig.returns) <;> simp [hh, hc] at hn
    refine ⟨?_, fun t hn => (hdone t hn).elim⟩
    rw [step_ret hs ht]
    cases hr : step env p s
    · exact False.elim (hdone _ hr)
    all_goals rfl
  | cons st rest =>
    rw [hs, List.all_cons, Bool.and_eq_true] at hb
    obtain ⟨hstep, hnext⟩ := step_cons (env := env) (p := p) hs hb.1
    refine ⟨hstep, fun t hn => ?_⟩
    obtain ⟨hbody, hterm, hcall⟩ := hnext t hn
    exact ⟨hcall.trans hc, hbody ▸ hb.2, xs, hterm.trans ht⟩

end Clif.VmctxLeaf
