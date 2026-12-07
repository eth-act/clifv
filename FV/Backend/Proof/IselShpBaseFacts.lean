import FV.Backend.Isel
import FV.Backend.Proof.IselShpBaseFactsDefs

namespace Backend.Proof.Cov

open Backend Isle Isle.Interp Isle.Aarch64

/-! ## Totality -/

/-- Term `t` has an internal constructor and is not `partial`. -/
def internalTotal (p : Program) (t : TermId) : Bool :=
  match termOf p t with
  | .ok term =>
    match term.kind with
    | .decl flags (some .internal) _ => !flags.isPartial
    | _ => false
  | .error _ => false

/-- **Every rule of every non-`partial` internal term has a total right-hand side.** -/
def totalProg (p : Program) : Bool :=
  (List.range p.ruleLists.size).all fun t =>
    !internalTotal p t || (p.rulesOf t).all fun r => totalE p r.rhs

/-- **Totality** (proven in `IselShpTotal`): a total expression, or a call of a non-`partial`
term, that does not throw returns a value. -/
def Totality : Prop :=
  (∀ (ctx : Ctx) (cfg : Config) (n : Nat) (e : Isle.Expr) (env : Isle.Interp.Env V)
    (s : LState × Array RuleId) (r : Option V) (s' : LState × Array RuleId),
    totalE program e = true → (evalExpr program (sem ctx) cfg n e env).run s = .ok (r, s') →
    r.isSome = true) ∧
  (∀ (ctx : Ctx) (cfg : Config) (n : Nat) (ty : TypeId) (t : TermId) (vs : List V)
    (s : LState × Array RuleId) (r : Option V) (s' : LState × Array RuleId),
    termTotal program t = true → (applyTerm program (sem ctx) cfg n ty t vs).run s = .ok (r, s') →
    r.isSome = true)

end Backend.Proof.Cov
