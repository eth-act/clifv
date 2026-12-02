import FV.Link.ConstPhiCompile
import FV.E2E.LegalSource
import FV.E2E.RetypeLegal

namespace Link

open E2E.LinkCheck Opt.Retype

/-- Preserve the link input's header and metadata. Reject a transformed input if its
printed CLIF does not parse back to the function selected for scalar legalization. -/
def retypeInput (fi : FnInput) : Except String FnInput :=
  let f := fi.src
  if useVec128 f then
    let g := prepareVec128 f
    let gi := { fi with clif := clifHeader fi.clif ++ g.print }
    if gi.src = g then .ok gi
    else .error s!"%{f.name}: retyped CLIF does not parse back to the selected function"
  else .ok fi

/-- The linker adapter passes exactly the shared preparation to scalar legalization. -/
theorem retypeInput_src {fi gi : FnInput} (h : retypeInput fi = .ok gi) :
    gi.src = prepareVec128 fi.src := by
  simp only [retypeInput] at h
  split at h
  next =>
    split at h
    next he => cases h; exact he
    next => contradiction
  next hu =>
    cases h
    simp only [prepareVec128, if_neg hu]

private theorem retypeInputs_src {fs gs : List FnInput}
    (h : fs.mapM retypeInput = .ok gs) :
    gs.map FnInput.src = fs.map (prepareVec128 ∘ FnInput.src) := by
  induction fs generalizing gs with
  | nil =>
    cases h
    rfl
  | cons f fs ih =>
    simp only [List.mapM_cons] at h
    cases hf : retypeInput f with
    | error e => simp [hf, Bind.bind, Except.bind] at h
    | ok g =>
      cases ht : fs.mapM retypeInput with
      | error e => simp [hf, ht, Bind.bind, Except.bind] at h
      | ok gt =>
        simp [hf, ht, Bind.bind, Except.bind, pure, Except.pure] at h
        subst gs
        simp only [List.map_cons, Function.comp_apply, retypeInput_src hf, ih ht]

/-- Retype the compilation copy, without changing the original bundle or placement metadata. -/
def LinkSpec.retypeVec128 (S : LinkSpec) : Except String LinkSpec := do
  let funcs ← S.funcs.mapM retypeInput
  return { S with funcs }

theorem LinkSpec.retypeVec128_src {S G : LinkSpec} (h : S.retypeVec128 = .ok G) :
    G.funcs.map FnInput.src = (S.funcs.map FnInput.src).map prepareVec128 := by
  cases hf : S.funcs.mapM retypeInput with
  | error e => simp [LinkSpec.retypeVec128, hf, Bind.bind, Except.bind] at h
  | ok gs =>
    simp [LinkSpec.retypeVec128, hf, Bind.bind, Except.bind, pure, Except.pure] at h
    subst G
    rw [List.map_map]
    exact retypeInputs_src hf

/-- The compilation copy's source program is the pointwise preparation of the original bundle. -/
theorem LinkSpec.retypeVec128_srcProg {S G : LinkSpec} (h : S.retypeVec128 = .ok G) :
    G.input0.srcProg = { S.input0.srcProg with
      funcs := S.input0.srcProg.funcs.map prepareVec128 } := by
  simp only [LinkSpec.input0, LinkInput.srcProg]
  rw [LinkSpec.retypeVec128_src h]

/-- Scalar legalization runs on the prepared functions, not on the original vector functions. -/
theorem LinkSpec.retypeVec128_prog {S G : LinkSpec} (h : S.retypeVec128 = .ok G) :
    G.input0.prog = E2E.LegalProgram.legalProg { S.input0.srcProg with
      funcs := S.input0.srcProg.funcs.map prepareVec128 } := by
  rw [LinkInput.prog_eq, LinkSpec.retypeVec128_srcProg h]

/-- The original bundle runs against the exact source program feeding scalar legalization. -/
theorem LinkSpec.retypeVec128_entry_refines {S G : LinkSpec} (h : S.retypeVec128 = .ok G)
    {env : Clif.Env} (hE : Opt.EnvKeepsSymbols env) {f : Clif.Function}
    {args : List Clif.Val} {cs : Clif.State} (hcs : E2E.ClifEntry f args cs) (fuel : Nat) :
    let cs' := E2E.prepareVec128Entry f cs
    E2E.ClifEntry (prepareVec128 f) args cs' ∧ cs'.frame.slots = cs.frame.slots ∧
    cs'.mem = cs.mem ∧ ∃ fuel', Opt.OutcomeRefines (Clif.runLoop env S.input0.srcProg fuel cs)
      (Clif.runLoop env G.input0.srcProg fuel' cs') := by
  rw [LinkSpec.retypeVec128_srcProg h]
  exact E2E.prepareVec128_entry_refines hE S.input0.srcProg hcs fuel

/-- A linked symbol still names the same function, with its body prepared for legalization. -/
theorem LinkSpec.retypeVec128_func {S G : LinkSpec} (h : S.retypeVec128 = .ok G)
    {n : String} {f : Clif.Function} (hf : S.input0.srcProg.func? n = some f) :
    G.input0.srcProg.func? n = some (prepareVec128 f) := by
  rw [LinkSpec.retypeVec128_srcProg h]
  unfold Clif.Program.func? at hf ⊢
  rw [List.find?_map]
  have he : (fun g : Clif.Function => g.name == n) ∘ prepareVec128 =
      (fun g : Clif.Function => g.name == n) := by
    funext g
    simp only [Function.comp_apply, (prepareVec128_simX g).name]
  rw [he, hf]
  rfl

end Link
