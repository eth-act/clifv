import FVTest.Backend.Main

/-! # Witnesses of `lean-backend`'s `outScopeLeB` over the invoked externs (#1152)

**The fixture (crypto-bigint's #1152 shape):**
* `%hm` takes ten `i64` parameters: x0-x7 and two on the stack (16 bytes).
* `%f` calls `%hm` directly with ten arguments (its stack-argument area: 16 bytes).
* `%g` is `%f` after a fold that removed the call: it still declares `%hm` (cg_clif keeps the
  preamble), has no call and no indirect call (its stack-argument area: 0 bytes).
* `%gi` declares `%hm` as well, does not call it, and has an indirect call.

`outScopeLeB` (narrowed to link-check's `outFits` check over the invoked externs, `okRWithTSRI`,
#1086) holds for `%f`, `%g`: `%g` invokes no extern, so `lean-backend --midval-opt` compiles it
(`parts`), and `outScopeB_of_le` gives `%g` the check over the invoked externs at the
program `[%hm]` (`outFitsI_g`). The text of `outScopeB_of_le` before #1152 (the check over every
declared extern, `outScopeB`) is false for the narrowed `outScopeLeB`: `outScopeB [%hm] %g` fails
(`outScopeB_of_le_old_false`). With an indirect call every declared extern counts, so
`outScopeLeB` fails for `%f`, `%gi` (`outScopeLeB_fgi_false`), and `lean-backend` compiles `%f`.

Decided by `native_decide` (witness only): `lake build FVTest.Backend.OutScopeLeWitness`. -/

namespace E2E.OutScopeLeWitness
set_option autoImplicit false

def srcHM : String := "function %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
    v10 = iadd v0, v9
    return v10
}
"

/-- A direct call of `%hm` with ten arguments, two on the stack. -/
def srcF : String := "function %f(i64) -> i64 system_v {
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64):
    v1 = call fn0(v0, v0, v0, v0, v0, v0, v0, v0, v0, v0)
    return v1
}
"

/-- `%f` with the call folded away: `%hm` declared, never called. -/
def srcG : String := "function %f(i64) -> i64 system_v {
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64):
    return v0
}
"

/-- `%hm` declared, never called directly, and an indirect call. -/
def srcGI : String := "function %f(i64) -> i64 system_v {
    sig0 = (i64) -> i64 system_v
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64):
    v1 = call_indirect sig0, v0(v0)
    return v1
}
"

/-- The first function of `src`, parsed. -/
def fnOf (src : String) : Clif.Function :=
  (((Clif.parseFile src).funcs.head?).bind fun p => p.func.toOption).getD default

def hm : Clif.Function := fnOf srcHM
def f : Clif.Function := fnOf srcF
def g : Clif.Function := fnOf srcG
def gi : Clif.Function := fnOf srcGI
/-- The program the externs name: `%hm`. -/
def P : Clif.Program := { funcs := [hm] }

/-- The fixture's facts, decided at once. -/
def checks : Bool :=
  decide (f.externs = g.externs) && outScopeLeB f g && E2E.LinkCheck.outScopeB P f &&
    !E2E.LinkCheck.outScopeB P g &&
    E2E.LinkCheck.outFitsIWithB P.func? f (E2E.LinkCheck.callStack f) && !outScopeLeB f gi

theorem checks_true : checks = true := by native_decide -- witness: native_decide

theorem parts : f.externs = g.externs ∧ outScopeLeB f g = true ∧
    E2E.LinkCheck.outScopeB P f = true ∧ E2E.LinkCheck.outScopeB P g = false ∧
    E2E.LinkCheck.outFitsIWithB P.func? f (E2E.LinkCheck.callStack f) = true ∧
    outScopeLeB f gi = false := by
  have h := checks_true
  simp only [checks, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hx, hle⟩, hf⟩, hg⟩, hi⟩, hgi⟩ := h
  exact ⟨hx, hle, hf, hg, hi, hgi⟩

/-- **With an indirect call every declared extern counts**: `outScopeLeB` fails for `%f`, `%gi`. -/
theorem outScopeLeB_fgi_false : outScopeLeB f gi = false := parts.2.2.2.2.2

/-- **`outScopeB_of_le` applies to the fixture**: `%g` passes link-check's `outFits` check over the
invoked externs at the program `[%hm]`. -/
theorem outFitsI_g : E2E.LinkCheck.outFitsIWithB P.func? g (E2E.LinkCheck.callStack g) = true :=
  outScopeB_of_le parts.2.1 parts.1 parts.2.2.2.2.1

/-- **`outScopeB_of_le`'s text before #1152 is false** for the narrowed `outScopeLeB`: `%g` keeps
`%f`'s check over the invoked externs but fails the check over every declared extern. -/
theorem outScopeB_of_le_old_false : ¬ ∀ {f g : Clif.Function}, outScopeLeB f g = true →
    f.externs = g.externs → ∀ {P : Clif.Program}, E2E.LinkCheck.outScopeB P f = true →
      E2E.LinkCheck.outScopeB P g = true := by
  intro hold
  have := hold parts.2.1 parts.1 parts.2.2.1
  rw [parts.2.2.2.1] at this
  cases this

end E2E.OutScopeLeWitness
