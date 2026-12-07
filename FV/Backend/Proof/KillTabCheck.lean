import FV.Isle.Generated.Program
import FV.Backend.MInstTypes
import FV.Backend.Proof.KillBaseDefs
import FV.Backend.Proof.KillGenDefs
import FV.Backend.Proof.TermSetRootsDefs
import FV.Backend.Proof.TermSetData
import FV.Backend.Proof.IselShpBaseFactsDefs

/-!
# Killed vregs of the ISLE lowering: the certificates over the rule tables

The kernel-checked certificates of `FV/Backend/Proof/KillTab.lean`, over the exported rule data
only: closure of `killTabS`/`killTabB` and of the root rules at allowed call sites
(`tabOkB_S`, `tabOkB_B`, `rootS_ok`, `rootB_ok`), the oracles in both sets, no variant term with
killed defs and no `invalid_reg` (`noX_ok`, `variants_ok`), `imm` in both sets and `nop`'s
right-hand side total (`totalE_nop`). No module of the instruction selector or of its proofs is
imported, so an edit there does not re-check them.
-/

namespace Backend.Proof.Kill

open Backend Backend.Proof Isle Isle.Interp Isle.Aarch64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- `killCall`, decided. -/
def killCallB (ty : TypeId) (t : TermId) : Bool :=
  match program.term? t with
  | some term =>
    match term.kind with
    | .enumVariant k => !(ty == tyMInst && isKVariant k)
    | _ => true
  | none => true

/-- A rule's terms are in `L` and its call sites are allowed. -/
def ruleOkB (L : List TermId) (rl : Rule) : Bool :=
  (ruleTerms rl).all (L.contains ·) && (ruleTys rl).all fun q => killCallB q.1 q.2

/-- Closure of `L` under the rules of its non-oracle terms. -/
def tabOkB (L : List TermId) : Bool :=
  L.all fun t => killOracles.contains t || (program.rulesOf t).all (ruleOkB L)

theorem tabOkB_S : tabOkB killTabS = true := by
  simp only [tabOkB, killTabS, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem tabOkB_B : tabOkB killTabB = true := by
  simp only [tabOkB, killTabB, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem rootS_ok : (program.rulesOf TId.lower).all
    (fun rl => killExcl.contains rl.id || ruleOkB killTabS rl) = true := by
  rw [show program.rulesOf TId.lower = R.«lower» from rfl, R.«lower»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem rootB_ok : (program.rulesOf TId.lower_branch).all (ruleOkB killTabB) = true := by
  rw [show program.rulesOf TId.lower_branch = R.«lower_branch» from rfl, R.«lower_branch»]
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem oracles_ok : killOracles.all (fun t => killTabS.contains t && killTabB.contains t) = true := by
  simp only [killOracles, List.all_cons, List.all_nil, Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

theorem noX_ok : (killTabS ++ killTabB).all (fun t => t != TId.«MInst.AtomicRMWLoop» &&
    t != TId.«MInst.AtomicCASLoop» && t != TId.«MInst.JTSequence» && t != TId.invalid_reg) = true := by
  simp only [List.all_append, killTabS, killTabB, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- The term-level form of the variant condition. -/
def varOkB (t : TermId) : Bool :=
  match program.term? t with
  | some term =>
    match term.kind with
    | .enumVariant k => !(term.ret == tyMInst && isKVariant k)
    | _ => true
  | none => true

theorem variants_ok : (killTabS ++ killTabB).all varOkB = true := by
  simp only [List.all_append, killTabS, killTabB, List.all_cons, List.all_nil,
    Bool.and_eq_true, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- `nop`'s right-hand side calls no `partial` term. -/
theorem totalE_nop : Cov.totalE program rule_lower_78.rhs = true := by decide +kernel

theorem killImm_ok : (killTabS.contains TId.imm && killTabB.contains TId.imm) = true := by
  decide +kernel

end Backend.Proof.Kill
