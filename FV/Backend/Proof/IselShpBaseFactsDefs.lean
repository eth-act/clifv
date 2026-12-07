import FV.Isle.Interp

/-!
# Totality of ISLE expressions

The totality checks of `FV/Backend/Proof/IselShpBaseFacts.lean` that the decided term tables
evaluate (`KillTabCheck.lean`); `IselShpBaseFacts` imports this module.
-/

namespace Backend.Proof.Cov

open Isle Isle.Interp

/-- A call of term `t` is total: `t` is not `partial`. -/
def termTotal (p : Program) (t : TermId) : Bool :=
  match termOf p t with
  | .ok term =>
    match term.kind with
    | .decl flags _ _ => !flags.isPartial
    | _ => true
  | .error _ => true

mutual
/-- No call of a `partial` term in the expression. -/
def totalE (p : Program) : Isle.Expr → Bool
  | .term _ t args => termTotal p t && totalL p args
  | .let _ bs body => totalB p bs && totalE p body
  | _ => true
/-- `totalE` of a list. -/
def totalL (p : Program) : List Isle.Expr → Bool
  | [] => true
  | e :: es => totalE p e && totalL p es
/-- `totalE` of `let*` bindings. -/
def totalB (p : Program) : List (VarId × TypeId × Isle.Expr) → Bool
  | [] => true
  | (_, _, e) :: bs => totalE p e && totalB p bs
end

end Backend.Proof.Cov
