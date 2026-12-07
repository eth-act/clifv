import FV.Isle.Generated.Ids

/-!
# Root and oracle policies for the certified ISLE term sets: the term lists

The lists of `FV/Backend/Proof/TermSetRoots.lean` that the decided term tables evaluate
(`KillTabCheck.lean`, `FV/E2E/LinkOwnCallsRunCheck.lean`); `TermSetRoots` imports this module.
-/

namespace Backend.Proof.Kill

open Isle Isle.Aarch64

/-- The black-box oracle terms: the only builders of data with killed defs. -/
def killOracles : List TermId := [TId.atomic_rmw_loop, TId.atomic_cas_loop, TId.br_table_impl]

/-- The excluded root rules of `lower`: `nop` (587, hand-checked) and the I128 rules 636, 637
(never match). -/
def killExcl : List RuleId := [587, 636, 637]

end Backend.Proof.Kill

namespace E2E.LinkCheck

open Isle

/-- The `call`/`call_indirect` rules of `lower`. -/
def callExcl : List RuleId := [1031, 1032, 1033]

end E2E.LinkCheck
