import FV.Isle.Syntax

/-!
# The typed call sites of an ISLE rule

`ruleTys`, the definition of `FV/Backend/Proof/KillGen.lean` that the decided term tables
evaluate (`KillTabCheck.lean`); `KillGen` imports this module. `applyTerm` builds an enum variant
with the *call site's* type, so the data-construction hook is asked only at call sites the model
allows (`UModel.C`).
-/

namespace Isle

mutual
/-- The typed call sites `(ty, t)` of an expression. -/
def exprTys : Expr → List (TypeId × TermId)
  | .term ty t args => (ty, t) :: exprTysL args
  | .let _ bs body => bindTys bs ++ exprTys body
  | _ => []
/-- `exprTys` of a list. -/
def exprTysL : List Expr → List (TypeId × TermId)
  | [] => []
  | e :: es => exprTys e ++ exprTysL es
/-- `exprTys` of `let*` bindings. -/
def bindTys : List (VarId × TypeId × Expr) → List (TypeId × TermId)
  | [] => []
  | (_, _, e) :: bs => exprTys e ++ bindTys bs
end

/-- The typed call sites of a rule: in its if-let right-hand sides and its right-hand side. -/
def ruleTys (r : Rule) : List (TypeId × TermId) :=
  r.iflets.flatMap (fun il => exprTys il.rhs) ++ exprTys r.rhs

end Isle
