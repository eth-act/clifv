import FV.Isle.Interp
import FV.Isle.Generated.Program
import FV.Backend.MInstTypes
import FV.Backend.Proof.KillBaseDefs
import FV.Backend.Proof.KillGenDefs
import FV.Backend.Proof.TermSetRootsDefs
import FV.Backend.Proof.TermSetData
import FV.Backend.Proof.IselContractDefs
import FV.Backend.Proof.KernelTab

/-!
# The ISLE call inversion per run: the certificates over the rule tables

The kernel-checked certificates of `FV/E2E/LinkOwnCallsRun.lean`, over the exported rule data
only: `callTab` is closed under its rules and under the root rules of `lower` (but the
`call`/`call_indirect` rules 1031–1033) and the closure-root rules of `lower_branch`, and no call
site of those rules builds `Call`/`CallInd` data (`callTab_closedB`, `callRootS_ok`,
`callRootB_ok`). No module of the instruction selector or of its proofs is imported, so an edit
there does not re-check them.
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Isle Isle.Interp Isle.Aarch64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- The `MInst` variants of a call. -/
def isCallV (k : Nat) : Bool := k == VIdx.MInst.Call || k == VIdx.MInst.CallInd

/-- `callSite`, decided. -/
def callSiteB (ty : TypeId) (t : TermId) : Bool :=
  match program.term? t with
  | some term =>
    match term.kind with
    | .enumVariant k => !(ty == tyMInst && isCallV k)
    | _ => true
  | none => true

/-- A rule's terms are in `callTab` and its call sites build no call data. -/
def callRuleOkB (rl : Rule) : Bool :=
  (ruleTerms rl).all (callTab.contains ·) && (ruleTys rl).all fun q => callSiteB q.1 q.2

/-! The certificates evaluate `callRuleOkB` with bit masks (`KernelTab.lean`): `callTab` membership
and the call variant terms of `program.terms`. -/

/-- Is the term a `Call`/`CallInd` variant? -/
def callVOf (term : Term) : Bool :=
  match term.kind with
  | .enumVariant k => isCallV k
  | _ => false

/-- `callTab` as a bit mask. -/
def callMask : Nat := natMask callTab

/-- The call variant terms of `program` as a bit mask. -/
def callVMask : Nat := idxMask callVOf program.terms.toList

theorem callSiteB_eq (ty : TypeId) (t : TermId) :
    callSiteB ty t = !(ty == tyMInst && callVMask.testBit t) := by
  unfold callSiteB callVMask Program.term?
  rw [testBit_idxMask, ← Array.getElem?_toList]
  cases program.terms.toList[t]? with
  | none => simp
  | some term =>
    simp only [Option.map_some, Option.getD_some, callVOf]
    split <;> simp_all

/-- `callRuleOkB` on the masks. -/
def callRuleOkM (rl : Rule) : Bool :=
  (ruleTerms rl).all (fun u => callMask.testBit u) &&
    (ruleTys rl).all fun q => !(q.1 == tyMInst && callVMask.testBit q.2)

theorem callRuleOkB_eq : callRuleOkB = callRuleOkM := by
  funext rl
  simp only [callRuleOkB, callRuleOkM, callMask, testBit_natMask, callSiteB_eq]

theorem callTab_closedB : callTab.all (fun t => (program.rulesOf t).all callRuleOkB) = true := by
  rw [callRuleOkB_eq]
  simp only [callTab, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

theorem callRootS_ok :
    (program.rulesOf TId.lower).all (fun rl => callExcl.contains rl.id || callRuleOkB rl) = true := by
  rw [callRuleOkB_eq, show program.rulesOf TId.lower = R.«lower» from rfl, R.«lower»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

theorem callRootB_ok :
    (program.rulesOf TId.lower_branch).all (fun rl => !closureRoot rl || callRuleOkB rl) = true := by
  rw [callRuleOkB_eq, show program.rulesOf TId.lower_branch = R.«lower_branch» from rfl,
    R.«lower_branch»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  decide_groups 10

end E2E.LinkCheck
