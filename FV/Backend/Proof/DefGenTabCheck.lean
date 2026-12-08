import FV.Backend.Proof.DefGenDom
import FV.Backend.Proof.TermSetData
import FV.Backend.Proof.KernelTab

/-!
# Definedness of the ISLE runs: the certificates over the rule tables

The kernel-checked certificates of `FV/Backend/Proof/DefGenTab.lean`, over the exported rule data
and the abstract interpreter (`DefGenDom`) only: every rule of every non-oracle, non-wrapper term
of `defTab` checks (`defTab_termOk`), the oracles are in `defTab` (`oracles_ok`), and the root
rules of `lower` and `lower_branch` check with the root summary (`rootLower_ok`,
`rootBranch_ok`). No module of the instruction selector or of its proofs is imported, so an edit
there does not re-check them.
-/

namespace Backend.Proof.DefGen

open Backend Isle Isle.Aarch64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The rules of term `t` apply terms of `defTab` and check with both summaries. -/
def termOkB (t : TermId) : Bool :=
  oracles.contains t || (wrapper program t).isSome ||
    match program.term? t with
    | some term => (program.rulesOf t).all fun rl =>
        (ruleTerms rl).all (defTab.contains ·) &&
        aRule program (term.args.map (tyA false)) (tyA false term.ret) rl &&
        aRule program (term.args.map (tyA true)) (tyA (zp.contains t) term.ret) rl
    | none => true

/-! The certificates evaluate `defTab` membership with a bit mask (`KernelTab.lean`). -/

/-- `defTab` as a bit mask. -/
def defMask : Nat := natMask defTab

/-- `termOkB` on the mask. -/
def termOkM (t : TermId) : Bool :=
  oracles.contains t || (wrapper program t).isSome ||
    match program.term? t with
    | some term => (program.rulesOf t).all fun rl =>
        (ruleTerms rl).all (fun u => defMask.testBit u) &&
        aRule program (term.args.map (tyA false)) (tyA false term.ret) rl &&
        aRule program (term.args.map (tyA true)) (tyA (zp.contains t) term.ret) rl
    | none => true

theorem termOkB_eq : termOkB = termOkM := by
  funext t
  simp only [termOkB, termOkM, defMask, testBit_natMask]

theorem defTab_termOk : defTab.all termOkB = true := by
  rw [termOkB_eq]
  simp only [defTab, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

theorem oracles_ok : oracles.all (defTab.contains ·) = true := by
  simp only [oracles, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

-- The root leaves carry whole rule literals; their elaboration exceeds the file-wide bound.
set_option maxHeartbeats 40000000 in
theorem rootLower_ok : (program.rulesOf TId.lower).all (fun rl => defExcl.contains rl.id ||
    ((ruleTerms rl).all (defTab.contains ·) &&
      aRule program [.cl true false] (.cl false false) rl)) = true := by
  simp only [← testBit_natMask defTab, show natMask defTab = defMask from rfl]
  rw [show program.rulesOf TId.lower = R.«lower» from rfl, R.«lower»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

set_option maxHeartbeats 40000000 in
theorem rootBranch_ok : (program.rulesOf TId.lower_branch).all (fun rl =>
    (ruleTerms rl).all (defTab.contains ·) &&
      aRule program [.cl true false, .cl false false] (.cl false false) rl) = true := by
  simp only [← testBit_natMask defTab, show natMask defTab = defMask from rfl]
  rw [show program.rulesOf TId.lower_branch = R.«lower_branch» from rfl, R.«lower_branch»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

end Backend.Proof.DefGen
