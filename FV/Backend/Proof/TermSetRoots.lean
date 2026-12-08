import FV.Backend.Proof.KillBase
import FV.Backend.Proof.IselContract
import FV.Backend.Proof.TermSetRootsDefs

/-!
# Root and oracle policies for the certified ISLE term sets

Shared by the untrusted term-set generator and the kernel-checked certificates. The generator
proposes literal term sets; the consumers independently prove closure, root coverage and safety.
-/

namespace Backend.Proof.Kill

open Backend Backend.Proof Isle Isle.Interp Isle.Aarch64

/-- The terms the statement root rules apply. -/
def killRootsS : List TermId :=
  ((program.rulesOf TId.lower).filter fun r => !killExcl.contains r.id).flatMap ruleTerms

/-- The terms the branch root rules apply. -/
def killRootsB : List TermId := (program.rulesOf TId.lower_branch).flatMap ruleTerms

end Backend.Proof.Kill

namespace E2E.LinkCheck

open Backend Backend.Proof Isle Isle.Interp Isle.Aarch64

/-- The terms the root rules apply: those of `lower` but 1031–1033, and those of the
closure-root rules of `lower_branch`. -/
def callRoots : List TermId :=
  ((program.rulesOf TId.lower).filter fun r => !callExcl.contains r.id).flatMap ruleTerms ++
    ((program.rulesOf TId.lower_branch).filter fun r => closureRoot r).flatMap ruleTerms

/-- The terms the root rules apply: those of `lower` but the `return` rule (1037), and those of
`lower_branch`. -/
def retRoots : List TermId :=
  ((program.rulesOf TId.lower).filter fun r => r.id != 1037).flatMap ruleTerms ++
    (program.rulesOf TId.lower_branch).flatMap ruleTerms

end E2E.LinkCheck
