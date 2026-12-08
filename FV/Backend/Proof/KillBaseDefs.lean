import FV.Isle.Generated.Ids

/-!
# Killed vregs of the ISLE lowering: the rule-data definitions

The definitions of `FV/Backend/Proof/KillBase.lean` that the decided term tables evaluate
(`KillTabCheck.lean`, `DefGenTabCheck.lean`): the terms a rule applies and the `MInst` variants
with killed defs. They read the generated ISLE data only; `KillBase` imports this module.
-/

namespace Isle

mutual
/-- The terms an expression applies. -/
def exprTerms : Expr → List TermId
  | .term _ t args => t :: exprTermsL args
  | .let _ bs body => bindTerms bs ++ exprTerms body
  | _ => []
/-- `exprTerms` of a list. -/
def exprTermsL : List Expr → List TermId
  | [] => []
  | e :: es => exprTerms e ++ exprTermsL es
/-- `exprTerms` of `let*` bindings. -/
def bindTerms : List (VarId × TypeId × Expr) → List TermId
  | [] => []
  | (_, _, e) :: bs => exprTerms e ++ bindTerms bs
end

mutual
/-- The terms a pattern applies (enum variants, structs, extern extractors). -/
def patTerms : Pattern → List TermId
  | .bind _ _ q => patTerms q
  | .term _ t args => t :: patTermsL args
  | .and _ ps => patTermsL ps
  | _ => []
/-- `patTerms` of a list. -/
def patTermsL : List Pattern → List TermId
  | [] => []
  | q :: qs => patTerms q ++ patTermsL qs
end

/-- The terms a rule applies: in its argument patterns, its if-lets and its right-hand side. -/
def ruleTerms (r : Rule) : List TermId :=
  patTermsL r.args ++ r.iflets.flatMap (fun il => patTerms il.lhs ++ exprTerms il.rhs) ++
    exprTerms r.rhs

end Isle

namespace Backend.Proof.Kill

open Isle.Aarch64

/-- The `MInst` variants with killed defs: the LL/SC loops and `JTSequence`. -/
def isKVariant (k : Nat) : Bool :=
  k == VIdx.MInst.AtomicRMWLoop || k == VIdx.MInst.AtomicCASLoop || k == VIdx.MInst.JTSequence

end Backend.Proof.Kill
