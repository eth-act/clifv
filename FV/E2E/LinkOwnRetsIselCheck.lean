import FV.Isle.Interp
import FV.Isle.Generated.Program
import FV.Backend.Proof.KillBaseDefs
import FV.Backend.Proof.TermSetData
import FV.Backend.Proof.KernelTab

/-!
# The ISLE inversion for `Rets`: the certificates over the rule tables

The kernel-checked certificates of `FV/E2E/LinkOwnRetsIsel.lean`, over the exported rule data
only: `retTab` is closed under its rules and under the root rules of `lower` (but the `return`
rule 1037) and of `lower_branch` (`retTab_closedB`, `retRootS_ok`, `retRootB_ok`). No module of
the instruction selector or of its proofs is imported, so an edit there does not re-check them.
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Isle Isle.Interp Isle.Aarch64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The terms of a rule are in `retTab`. -/
def retRuleOkB (rl : Rule) : Bool := (ruleTerms rl).all (retTab.contains ·)

/-- `retTab` as a bit mask (`KernelTab.lean`), for the certificates. -/
def retMask : Nat := natMask retTab

/-- `retRuleOkB` on the mask. -/
def retRuleOkM (rl : Rule) : Bool := (ruleTerms rl).all fun u => retMask.testBit u

theorem retRuleOkB_eq : retRuleOkB = retRuleOkM := by
  funext rl
  simp only [retRuleOkB, retRuleOkM, retMask, testBit_natMask]

theorem retTab_closedB : retTab.all (fun t => (program.rulesOf t).all retRuleOkB) = true := by
  rw [retRuleOkB_eq]
  simp only [retTab, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

theorem retRootS_ok : (program.rulesOf TId.lower).all (fun rl => rl.id == 1037 || retRuleOkB rl) = true := by
  rw [retRuleOkB_eq, show program.rulesOf TId.lower = R.«lower» from rfl, R.«lower»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

theorem retRootB_ok : (program.rulesOf TId.lower_branch).all retRuleOkB = true := by
  rw [retRuleOkB_eq, show program.rulesOf TId.lower_branch = R.«lower_branch» from rfl,
    R.«lower_branch»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

end E2E.LinkCheck
