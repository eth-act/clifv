import FV.Isle.Syntax

/-!
# A generic ISLE rule interpreter

`Isle.Interp.run p sem cfg term args st` evaluates the internal constructor `term` of the ISLE
program `p` (exported data, `FV/Isle/Syntax.lean`) on argument values `args`, following the
execution model of the Rust code `cranelift-isle` generates
(`cranelift/isle/docs/language-reference.md`, "ISLE to Rust"; `cranelift-isle` `trie_again.rs`,
`codegen.rs`):

* **Rule selection.** The rules of a term are tried in descending priority. Within one
  priority, `cranelift-isle`'s overlap check rejects any two rules that may both match, so at
  most one can; the interpreter tries them in source order and, with `cfg.checkOverlap`,
  verifies the rest of the class does not also match (`Err.ambiguous`).
* **Match phase.** A rule matches if its argument patterns match and then each `if-let`, in
  order, evaluates its expression (which may call pure, possibly `partial`, constructors;
  failure means "rule does not match") and matches its pattern. Extern extractors are fallible
  unless declared infallible. The match phase has no effect on the embedding state: after a
  failed attempt the state is restored.
* **Commit.** The first matching rule is committed; its right-hand side is evaluated
  left-to-right, innermost first (`sema::Expr::visit` order), threading the state through extern
  constructors. A `partial` constructor failing on the right-hand side makes the whole term
  fail (the generated `?`), with no backtracking into other rules.
* **No rule.** A `partial` term returns `none`; a total term is an error (`Err.noRule`,
  the generated `unreachable!` panic).
* **Trace.** Each committed rule whose right-hand side succeeds is appended to the trace
  *after* its right-hand side ran (post-order), which is exactly where Cranelift's generated
  code emits its `trace-log` line (`log::debug!("ISLE {term} {file} line {n}")`).
* **Multi terms** (`decl multi`) are unsupported by `run` (`Err.unsupported`); the aarch64 unit
  has none. `runMulti` (below) interprets them, for the mid-end unit's `simplify`.
* **Fuel.** Every expression node and term application costs one unit (`Err.outOfFuel`).

The interpreter is independent of CLIF and Arm: values `V`, the embedding state `σ`, and the
meaning of extern constructors/extractors and constants are supplied by `Sem V σ`.
-/

namespace Isle

/-- Result of an extern Rust function modelled in Lean. -/
inductive ExtResult (α : Type) where
  | ok (a : α)
  /-- A fallible function returned `None`. -/
  | fail
  /-- The embedding does not model this call; interpretation aborts. -/
  | unmodeled (what : String)
  deriving Repr, Inhabited

/-- Semantics of the embedding (the Rust `Context` implementation, types and constants). -/
structure Sem (V σ : Type) where
  /-- Integer literal of the ISLE type `ty`. -/
  int : TypeId → Int → V
  /-- Boolean literal. -/
  bool : Bool → V
  /-- Extern constant `$name` of type `ty` (`none`: unmodeled). -/
  prim : TypeId → String → Option V
  /-- Value equality, for repeated variables and constant patterns. -/
  eq : V → V → Bool
  /-- Build variant number `k` of the enum type `ty` (`k = 0` for a struct type) from fields. -/
  mkData : TypeId → Nat → List V → V
  /-- Destructure a value of the enum/struct type `ty` into its variant number and fields
  (`none`: the value is not of that type, which is an error). -/
  unData : TypeId → V → Option (Nat × List V)
  /-- Extern constructor of `term` on `args`. -/
  ctor : Term → List V → σ → ExtResult (V × σ)
  /-- Extern extractor of `term`: the input value to the term's argument values. -/
  extract : Term → V → σ → ExtResult (List V)

/-- Interpretation errors (as opposed to "no rule matched" of a partial term, which is a
`none` result). -/
inductive Err where
  | unmodeled (what : String)
  | outOfFuel
  /-- No rule of a total term matched (the generated code panics). -/
  | noRule (term : String)
  /-- Two rules of the same priority matched (`Config.checkOverlap`). -/
  | ambiguous (term : String) (rules : List String)
  /-- An extern extractor declared infallible, or a total extern constructor, failed. -/
  | infallibleFailed (term : String)
  | unsupported (what : String)
  /-- Ill-formed program or values (type confusion, unbound variable, arity mismatch). -/
  | malformed (msg : String)
  deriving Repr, DecidableEq, Inhabited

structure Config where
  /-- Also check that no other rule of the chosen rule's priority matches. -/
  checkOverlap : Bool := false
  fuel : Nat := 1000000
  deriving Repr, Inhabited

namespace Interp

/-- Variable environment of a rule, indexed by `VarId`. -/
abbrev Env (V : Type) := Array (Option V)

/-- Interpreter monad: embedding state and trace of fired rule ids. -/
abbrev M (σ : Type) := StateT (σ × Array RuleId) (Except Err)

variable {V σ : Type} (p : Program) (sem : Sem V σ) (cfg : Config)

def termOf (t : TermId) : Except Err Term :=
  match p.term? t with
  | some term => pure term
  | none => throw (.malformed s!"unknown term {t}")

mutual
/-- Match `pat` against `v`, extending `env`; `none` if it does not match. -/
def matchPat (st : σ) : Pattern → V → Env V → Except Err (Option (Env V))
  | .bind _ x sub, v, env =>
    if x < env.size then matchPat st sub v (env.set! x (some v))
    else throw (.malformed s!"variable {x} out of range")
  | .var _ x, v, env =>
    match env[x]? with
    | some (some w) => pure (if sem.eq v w then some env else none)
    | _ => throw (.malformed s!"unbound variable {x}")
  | .constBool _ b, v, env => pure (if sem.eq v (sem.bool b) then some env else none)
  | .constInt ty i, v, env => pure (if sem.eq v (sem.int ty i) then some env else none)
  | .constPrim ty n, v, env =>
    match sem.prim ty n with
    | some c => pure (if sem.eq v c then some env else none)
    | none => throw (.unmodeled s!"constant ${n}")
  | .wildcard _, _, env => pure (some env)
  | .and _ ps, v, env => matchAll st ps v env
  | .term ty t args, v, env => do
    let term ← termOf p t
    match term.kind with
    | .enumVariant k =>
      match sem.unData ty v with
      | some (k', fs) => if k == k' then matchArgs st args fs env else pure none
      | none => throw (.malformed s!"value is not of type {p.typeName ty} (term {term.name})")
    | .struct =>
      match sem.unData ty v with
      | some (_, fs) => matchArgs st args fs env
      | none => throw (.malformed s!"value is not of type {p.typeName ty} (term {term.name})")
    | .decl flags _ (some (.external _ infallible)) =>
      if flags.isMulti then throw (.unsupported s!"multi extractor {term.name}") else
      match sem.extract term v st with
      | .ok fs => matchArgs st args fs env
      | .fail => if infallible then throw (.infallibleFailed term.name) else pure none
      | .unmodeled w => throw (.unmodeled w)
    | _ => throw (.malformed s!"term {term.name} has no extern extractor (unexpanded pattern)")
/-- Match every pattern against the same value (`and`). -/
def matchAll (st : σ) : List Pattern → V → Env V → Except Err (Option (Env V))
  | [], _, env => pure (some env)
  | q :: qs, v, env => do
    match ← matchPat st q v env with
    | some env' => matchAll st qs v env'
    | none => pure none
/-- Match patterns against values pointwise. -/
def matchArgs (st : σ) : List Pattern → List V → Env V → Except Err (Option (Env V))
  | [], [], env => pure (some env)
  | q :: qs, w :: ws, env => do
    match ← matchPat st q w env with
    | some env' => matchArgs st qs ws env'
    | none => pure none
  | _, _, _ => throw (.malformed "arity mismatch in pattern")
end

/-- Append a fired rule to the trace. -/
def fire (r : RuleId) : M σ Unit := modify fun (s, tr) => (s, tr.push r)

/-- The rules of one priority class starting at the head of `rs`, and the rest. -/
def splitClass (prio : Int) : List Rule → List Rule × List Rule
  | [] => ([], [])
  | r :: rs =>
    if r.prio == prio then
      let (a, b) := splitClass prio rs
      (r :: a, b)
    else ([], r :: rs)

mutual
/-- Evaluate an expression; `none` means a `partial` constructor failed. -/
def evalExpr : Nat → Expr → Env V → M σ (Option V)
  | 0, _, _ => throw .outOfFuel
  | _ + 1, .var _ x, env =>
    match env[x]? with
    | some (some v) => pure (some v)
    | _ => throw (.malformed s!"unbound variable {x}")
  | _ + 1, .constBool _ b, _ => pure (some (sem.bool b))
  | _ + 1, .constInt ty i, _ => pure (some (sem.int ty i))
  | _ + 1, .constPrim ty n, _ =>
    match sem.prim ty n with
    | some c => pure (some c)
    | none => throw (.unmodeled s!"constant ${n}")
  | n + 1, .let _ binds body, env => do
    match ← evalBinds n binds env with
    | some env' => evalExpr n body env'
    | none => pure none
  | n + 1, .term ty t args, env => do
    match ← evalArgs n args env with
    | some vs => applyTerm n ty t vs
    | none => pure none
/-- Evaluate arguments left to right. -/
def evalArgs : Nat → List Expr → Env V → M σ (Option (List V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], _ => pure (some [])
  | n + 1, e :: es, env => do
    match ← evalExpr n e env with
    | none => pure none
    | some v =>
      match ← evalArgs n es env with
      | some vs => pure (some (v :: vs))
      | none => pure none
/-- Evaluate `let*` bindings. -/
def evalBinds : Nat → List (VarId × TypeId × Expr) → Env V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure (some env)
  | n + 1, (x, _, e) :: bs, env => do
    match ← evalExpr n e env with
    | none => pure none
    | some v =>
      if x < env.size then evalBinds n bs (env.set! x (some v))
      else throw (.malformed s!"variable {x} out of range")
/-- Apply the constructor of term `t` (result type `ty`) to values. -/
def applyTerm : Nat → TypeId → TermId → List V → M σ (Option V)
  | 0, _, _, _ => throw .outOfFuel
  | n + 1, ty, t, vs => do
    let term ← termOf p t
    match term.kind with
    | .enumVariant k => pure (some (sem.mkData ty k vs))
    | .struct => pure (some (sem.mkData ty 0 vs))
    | .decl flags (some (.external _)) _ =>
      if flags.isMulti then throw (.unsupported s!"multi constructor {term.name}") else
      let (st, tr) ← get
      match sem.ctor term vs st with
      | .ok (v, st') => do set (st', tr); pure (some v)
      | .fail => if flags.isPartial then pure none else throw (.infallibleFailed term.name)
      | .unmodeled w => throw (.unmodeled w)
    | .decl flags (some .internal) _ =>
      if flags.isMulti then throw (.unsupported s!"multi constructor {term.name}") else
      match ← selectRule n term (p.rulesOf t) vs with
      | none => if flags.isPartial then pure none else throw (.noRule term.name)
      | some (r, env) => do
        match ← evalExpr n r.rhs env with
        | some v => do fire r.id; pure (some v)
        | none => pure none
    | _ => throw (.malformed s!"term {term.name} has no constructor")
/-- Match phase of one rule: argument patterns, then the if-lets. -/
def matchRule : Nat → Rule → List V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | n + 1, r, vs => do
    let (st, _) ← get
    match ← matchArgs p sem st r.args vs (Array.replicate r.vars.length none) with
    | none => pure none
    | some env => matchIfLets n r.iflets env
def matchIfLets : Nat → List IfLet → Env V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure (some env)
  | n + 1, il :: ils, env => do
    match ← evalExpr n il.rhs env with
    | none => pure none
    | some v =>
      let (st, _) ← get
      match ← matchPat p sem st il.lhs v env with
      | none => pure none
      | some env' => matchIfLets n ils env'
/-- Try one rule; on failure restore the state (the match phase is pure). -/
def tryRule : Nat → Rule → List V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | n + 1, r, vs => do
    let saved ← get
    match ← matchRule n r vs with
    | some env => pure (some env)
    | none => do set saved; pure none
/-- Rules of the same priority as a chosen rule that also match (for `checkOverlap`). -/
def alsoMatching : Nat → List Rule → List V → M σ (List String)
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], _ => pure []
  | n + 1, r :: rs, vs => do
    let saved ← get
    let m ← matchRule n r vs
    set saved
    let rest ← alsoMatching n rs vs
    pure (if m.isSome then r.name :: rest else rest)
/-- The first matching rule in `ruleBefore` order. -/
def selectRule : Nat → Term → List Rule → List V → M σ (Option (Rule × Env V))
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _ => pure none
  | n + 1, term, r :: rs, vs => do
    match ← tryRule n r vs with
    | none => selectRule n term rs vs
    | some env =>
      if cfg.checkOverlap then do
        let sameClass := (splitClass r.prio rs).1
        let others ← alsoMatching n sameClass vs
        if others.isEmpty then pure (some (r, env))
        else throw (.ambiguous term.name (r.name :: others))
      else pure (some (r, env))
end

end Interp

/-- Result of interpreting a term: its value (`none`: a partial term failed), the final
embedding state, and the fired rules in Cranelift `trace-log` order. -/
structure RunResult (V σ : Type) where
  value : Option V
  state : σ
  trace : List RuleId

/-- Interpret the constructor of the term named `term` on `args` from state `st`. -/
def Interp.run {V σ : Type} (p : Program) (sem : Sem V σ) (cfg : Config) (term : String)
    (args : List V) (st : σ) : Except Err (RunResult V σ) := do
  let some t := p.termByName? term | throw (.malformed s!"unknown term {term}")
  let (v, st', tr) ← (Interp.applyTerm p sem cfg cfg.fuel t.ret t.id args).run (st, #[])
  pure ⟨v, st', tr.toList⟩

/-- Names of traced rules. -/
def Program.ruleNames (p : Program) (ids : List RuleId) : List String :=
  ids.map fun r => (p.rule? r).elim s!"<rule {r}>" (·.name)

namespace Interp

/-! ## Rule selection without the failing rules' match phase (compiled code)

`selectRule` tries the rules of a term in order; `lower` has 517, and most fail on their first
argument pattern (another instruction format or opcode), after the match phase built the rule's
environment and threaded the state. `quickArgs` evaluates the argument patterns without an
environment: it decides `.none` only where `matchArgs` certainly returns `ok none`
(`quickArgs_ok`), so `selectRuleI` passes such a rule over with exactly the fuel `selectRule`
spends on it. The `…I` block is the single-term interpreter with that test in `selectRuleI`;
`applyTerm_eq_applyTermI` and `run_eq_runI` (`@[csimp]`) make the compiled code use it, while
every definition and theorem stays about `applyTerm` and `run`. -/

/-- How a pattern match certainly ends, decided without the environment. -/
inductive Cert where
  /-- `ok none` for every environment of the size. -/
  | none
  /-- `ok (some env')` with `env'` of the same size, for every environment of the size. -/
  | some
  | unknown
  deriving DecidableEq

variable {V σ : Type} (p : Program) (sem : Sem V σ) (cfg : Config)

mutual
/-- `matchPat`'s outcome where it does not depend on the environment (of size `size`). -/
def quickPat (st : σ) (size : Nat) : Pattern → V → Cert
  | .bind _ x sub, v => if x < size then quickPat st size sub v else .unknown
  | .var _ _, _ => .unknown
  | .constBool _ b, v => if sem.eq v (sem.bool b) then .some else .none
  | .constInt ty i, v => if sem.eq v (sem.int ty i) then .some else .none
  | .constPrim ty n, v =>
    match sem.prim ty n with
    | some c => if sem.eq v c then .some else .none
    | none => .unknown
  | .wildcard _, _ => .some
  | .and _ ps, v => quickAll st size ps v
  | .term ty t args, v =>
    match p.term? t with
    | none => .unknown
    | some term =>
      match term.kind with
      | .enumVariant k =>
        match sem.unData ty v with
        | some (k', fs) => if k == k' then quickArgs st size args fs else .none
        | none => .unknown
      | .struct =>
        match sem.unData ty v with
        | some (_, fs) => quickArgs st size args fs
        | none => .unknown
      | .decl flags _ (some (.external _ infallible)) =>
        if flags.isMulti then .unknown else
        match sem.extract term v st with
        | .ok fs => quickArgs st size args fs
        | .fail => if infallible then .unknown else .none
        | .unmodeled _ => .unknown
      | _ => .unknown
/-- `matchAll`'s outcome where it does not depend on the environment. -/
def quickAll (st : σ) (size : Nat) : List Pattern → V → Cert
  | [], _ => .some
  | q :: qs, v =>
    match quickPat st size q v with
    | .some => quickAll st size qs v
    | c => c
/-- `matchArgs`'s outcome where it does not depend on the environment. -/
def quickArgs (st : σ) (size : Nat) : List Pattern → List V → Cert
  | [], [] => .some
  | q :: qs, w :: ws =>
    match quickPat st size q w with
    | .some => quickArgs st size qs ws
    | c => c
  | _, _ => .unknown
end

/-- What a certain outcome says about a match result. -/
def Cert.Holds (size : Nat) : Cert → Except Err (Option (Env V)) → Prop
  | .none, r => r = .ok Option.none
  | .some, r => ∃ env' : Env V, r = .ok (Option.some env') ∧ env'.size = size
  | .unknown, _ => True

mutual
theorem quickPat_ok (st : σ) (size : Nat) (pat : Pattern) (v : V) (env : Env V)
    (hs : env.size = size) :
    (quickPat p sem st size pat v).Holds size (matchPat p sem st pat v env) := by
  cases pat with
  | bind ty x sub =>
    simp only [quickPat, matchPat]
    by_cases hx : x < size
    · simp only [hx, ite_true, hs ▸ hx]
      exact quickPat_ok st size sub v _ (by simp [hs])
    · simp only [hx, ite_false]; trivial
  | var ty x => simp only [quickPat]; trivial
  | constBool ty b =>
    simp only [quickPat, matchPat]
    split <;> simp_all [Cert.Holds, pure, Except.pure]
  | constInt ty i =>
    simp only [quickPat, matchPat]
    split <;> simp_all [Cert.Holds, pure, Except.pure]
  | constPrim ty n =>
    simp only [quickPat, matchPat]
    split
    · split <;> simp_all [Cert.Holds, pure, Except.pure]
    · trivial
  | wildcard ty => exact ⟨env, rfl, hs⟩
  | and ty ps => exact quickAll_ok st size ps v env hs
  | term ty t args =>
    simp only [quickPat, matchPat, termOf]
    cases ht : p.term? t with
    | none => trivial
    | some term =>
      simp only [bind, Except.bind, pure, Except.pure]
      cases term.kind with
      | enumVariant k =>
        simp only
        cases sem.unData ty v with
        | none => trivial
        | some kf =>
          obtain ⟨k', fs⟩ := kf
          simp only
          by_cases hk : (k == k') = true
          · simp only [hk, ite_true]; exact quickArgs_ok st size args fs env hs
          · simp only [hk, ite_false, Bool.false_eq_true]; rfl
      | struct =>
        simp only
        cases sem.unData ty v with
        | none => trivial
        | some kf => exact quickArgs_ok st size args kf.2 env hs
      | decl flags ctor ex =>
        cases ex with
        | none => trivial
        | some e =>
          cases e with
          | internal => trivial
          | external f infallible =>
            simp only
            by_cases hm : flags.isMulti = true
            · simp only [hm, ite_true]; trivial
            · simp only [hm, ite_false, Bool.false_eq_true]
              cases sem.extract term v st with
              | ok fs => exact quickArgs_ok st size args fs env hs
              | fail =>
                cases infallible
                · simp [Cert.Holds]
                · trivial
              | unmodeled w => trivial
theorem quickAll_ok (st : σ) (size : Nat) (ps : List Pattern) (v : V) (env : Env V)
    (hs : env.size = size) :
    (quickAll p sem st size ps v).Holds size (matchAll p sem st ps v env) := by
  cases ps with
  | nil => exact ⟨env, rfl, hs⟩
  | cons q qs =>
    simp only [quickAll, matchAll]
    have h := quickPat_ok st size q v env hs
    revert h
    cases quickPat p sem st size q v with
    | none => intro h; simp [Cert.Holds] at h ⊢; simp [h, bind, Except.bind, pure, Except.pure]
    | some =>
      intro h
      obtain ⟨env', he, hs'⟩ := h
      simp only [he, bind, Except.bind]
      exact quickAll_ok st size qs v env' hs'
    | unknown => intro _; trivial
theorem quickArgs_ok (st : σ) (size : Nat) (ps : List Pattern) (vs : List V) (env : Env V)
    (hs : env.size = size) :
    (quickArgs p sem st size ps vs).Holds size (matchArgs p sem st ps vs env) := by
  cases ps with
  | nil =>
    cases vs with
    | nil => exact ⟨env, rfl, hs⟩
    | cons _ _ => simp only [quickArgs]; trivial
  | cons q qs =>
    cases vs with
    | nil => simp only [quickArgs]; trivial
    | cons w ws =>
      simp only [quickArgs, matchArgs]
      have h := quickPat_ok st size q w env hs
      revert h
      cases quickPat p sem st size q w with
      | none => intro h; simp [Cert.Holds] at h ⊢; simp [h, bind, Except.bind, pure, Except.pure]
      | some =>
        intro h
        obtain ⟨env', he, hs'⟩ := h
        simp only [he, bind, Except.bind]
        exact quickArgs_ok st size qs ws env' hs'
      | unknown => intro _; trivial
end

/-- The rule's argument patterns certainly do not match `vs` (`matchArgs` gives `ok none`). -/
def skipRule (st : σ) (r : Rule) (vs : List V) : Bool :=
  quickArgs p sem st r.vars.length r.args vs == .none

theorem matchArgs_of_skipRule (st : σ) (r : Rule) (vs : List V)
    (h : skipRule p sem st r vs = true) :
    matchArgs p sem st r.args vs (Array.replicate r.vars.length none) = .ok none := by
  have := quickArgs_ok p sem st r.vars.length r.args vs (Array.replicate r.vars.length none)
    (by simp)
  simp only [skipRule, beq_iff_eq] at h
  rw [h] at this
  exact this

/-- The extern extractor's result on the first argument value for one term `t`, computed once
per `selectRuleI` call (most of `lower`'s rules start with the same extractor,
`inst_data_value`); `RootOk` says it is that result. -/
abbrev RootExt (V : Type) := Option (TermId × ExtResult (List V))

/-- `rc` holds the extractor result of its term on `v`. -/
def RootOk (st : σ) (v : V) : RootExt V → Prop
  | none => True
  | some (t, res) => ∀ term, p.term? t = some term → res = sem.extract term v st

mutual
/-- `quickPat` on the first argument value, taking the extractor result from `rc`. -/
def quickPatR (st : σ) (size : Nat) (rc : RootExt V) : Pattern → V → Cert
  | .bind _ x sub, v => if x < size then quickPatR st size rc sub v else .unknown
  | .and _ ps, v => quickAllR st size rc ps v
  | .term ty t args, v =>
    match rc with
    | some (t', res) =>
      if t' == t then
        match p.term? t with
        | none => .unknown
        | some term =>
          match term.kind with
          | .decl flags _ (some (.external _ infallible)) =>
            if flags.isMulti then .unknown else
            match res with
            | .ok fs => quickArgs p sem st size args fs
            | .fail => if infallible then .unknown else .none
            | .unmodeled _ => .unknown
          | _ => quickPat p sem st size (.term ty t args) v
      else quickPat p sem st size (.term ty t args) v
    | none => quickPat p sem st size (.term ty t args) v
  | .var ty x, v => quickPat p sem st size (.var ty x) v
  | .constBool ty b, v => quickPat p sem st size (.constBool ty b) v
  | .constInt ty i, v => quickPat p sem st size (.constInt ty i) v
  | .constPrim ty n, v => quickPat p sem st size (.constPrim ty n) v
  | .wildcard ty, v => quickPat p sem st size (.wildcard ty) v
/-- `quickAll` on the first argument value, taking the extractor result from `rc`. -/
def quickAllR (st : σ) (size : Nat) (rc : RootExt V) : List Pattern → V → Cert
  | [], _ => .some
  | q :: qs, v =>
    match quickPatR st size rc q v with
    | .some => quickAllR st size rc qs v
    | c => c
end

mutual
theorem quickPatR_eq (st : σ) (size : Nat) (rc : RootExt V) (pat : Pattern) (v : V)
    (h : RootOk p sem st v rc) : quickPatR p sem st size rc pat v = quickPat p sem st size pat v := by
  cases pat with
  | bind ty x sub =>
    simp only [quickPatR, quickPat]
    split
    · exact quickPatR_eq st size rc sub v h
    · rfl
  | and ty ps => simp only [quickPatR, quickPat]; exact quickAllR_eq st size rc ps v h
  | term ty t args =>
    cases rc with
    | none => rfl
    | some tr =>
      obtain ⟨t', res⟩ := tr
      simp only [quickPatR]
      by_cases ht : (t' == t) = true
      · simp only [ht, ite_true]
        have htt : t' = t := by simpa using ht
        subst htt
        cases hterm : p.term? t' with
        | none => simp only [quickPat, hterm]
        | some term =>
          have hres := h term hterm
          simp only [quickPat, hterm]
          cases term.kind with
          | decl flags ctor ex =>
            cases ex with
            | none => rfl
            | some e =>
              cases e with
              | internal => rfl
              | external f inf => simp only [hres]
          | _ => rfl
      · simp only [ht, Bool.false_eq_true, ite_false]
  | var => rfl
  | constBool => rfl
  | constInt => rfl
  | constPrim => rfl
  | wildcard => rfl
theorem quickAllR_eq (st : σ) (size : Nat) (rc : RootExt V) (ps : List Pattern) (v : V)
    (h : RootOk p sem st v rc) : quickAllR p sem st size rc ps v = quickAll p sem st size ps v := by
  cases ps with
  | nil => rfl
  | cons q qs =>
    simp only [quickAllR, quickAll, quickPatR_eq st size rc q v h, quickAllR_eq st size rc qs v h]
end

/-- `RootOk` on the first value of an argument list. -/
def RootOkL (st : σ) (vs : List V) (rc : RootExt V) : Prop :=
  match vs with
  | [] => True
  | v :: _ => RootOk p sem st v rc

/-- `skipRule` with the first argument's extractor result from `rc`. -/
def skipRuleR (st : σ) (rc : RootExt V) (r : Rule) (vs : List V) : Bool :=
  (match r.args, vs with
    | q :: qs, w :: ws =>
      match quickPatR p sem st r.vars.length rc q w with
      | .some => quickArgs p sem st r.vars.length qs ws
      | c => c
    | ps, ws => quickArgs p sem st r.vars.length ps ws) == .none

theorem skipRuleR_eq (st : σ) (rc : RootExt V) (r : Rule) (vs : List V)
    (h : RootOkL p sem st vs rc) : skipRuleR p sem st rc r vs = skipRule p sem st r vs := by
  simp only [skipRuleR, skipRule]
  cases hr : r.args with
  | nil => cases vs <;> simp [quickArgs]
  | cons q qs =>
    cases vs with
    | nil => simp [quickArgs]
    | cons w ws =>
      simp only [quickArgs, quickPatR_eq p sem st _ rc q w h]

/-- The first rule whose first argument pattern starts with an extern extractor term. -/
def rootTerm? : List Rule → Option TermId
  | [] => none
  | r :: rs =>
    match r.args with
    | .term _ t _ :: _ => some t
    | .bind _ _ (.term _ t _) :: _ => some t
    | _ => rootTerm? rs

/-- The root extractor result for a rule list of at least two rules. -/
def rootExt (st : σ) (rules : List Rule) (vs : List V) : RootExt V :=
  match rules, vs with
  | _ :: _ :: _, v :: _ =>
    match rootTerm? rules with
    | some t =>
      match p.term? t with
      | some term =>
        match term.kind with
        | .decl flags _ (some (.external _ _)) =>
          if flags.isMulti then none else some (t, sem.extract term v st)
        | _ => none
      | none => none
    | none => none
  | _, _ => none

theorem rootExt_ok (st : σ) (rules : List Rule) (vs : List V) :
    RootOkL p sem st vs (rootExt p sem st rules vs) := by
  unfold rootExt
  split
  · rename_i v _
    simp only [RootOkL]
    split
    · rename_i t _
      split
      · rename_i term hterm
        split
        · split
          · trivial
          · intro term' h'
            rw [hterm] at h'
            cases h'
            rfl
        · trivial
      · trivial
    · trivial
  · cases vs <;> simp [RootOkL, RootOk]


mutual
/-- (`…I`: the compiled copy) Evaluate an expression; `none` means a `partial` constructor failed. -/
def evalExprI : Nat → Expr → Env V → M σ (Option V)
  | 0, _, _ => throw .outOfFuel
  | _ + 1, .var _ x, env =>
    match env[x]? with
    | some (some v) => pure (some v)
    | _ => throw (.malformed s!"unbound variable {x}")
  | _ + 1, .constBool _ b, _ => pure (some (sem.bool b))
  | _ + 1, .constInt ty i, _ => pure (some (sem.int ty i))
  | _ + 1, .constPrim ty n, _ =>
    match sem.prim ty n with
    | some c => pure (some c)
    | none => throw (.unmodeled s!"constant ${n}")
  | n + 1, .let _ binds body, env => do
    match ← evalBindsI n binds env with
    | some env' => evalExprI n body env'
    | none => pure none
  | n + 1, .term ty t args, env => do
    match ← evalArgsI n args env with
    | some vs => applyTermI n ty t vs
    | none => pure none
/-- Evaluate arguments left to right. -/
def evalArgsI : Nat → List Expr → Env V → M σ (Option (List V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], _ => pure (some [])
  | n + 1, e :: es, env => do
    match ← evalExprI n e env with
    | none => pure none
    | some v =>
      match ← evalArgsI n es env with
      | some vs => pure (some (v :: vs))
      | none => pure none
/-- Evaluate `let*` bindings. -/
def evalBindsI : Nat → List (VarId × TypeId × Expr) → Env V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure (some env)
  | n + 1, (x, _, e) :: bs, env => do
    match ← evalExprI n e env with
    | none => pure none
    | some v =>
      if x < env.size then evalBindsI n bs (env.set! x (some v))
      else throw (.malformed s!"variable {x} out of range")
/-- Apply the constructor of term `t` (result type `ty`) to values. -/
def applyTermI : Nat → TypeId → TermId → List V → M σ (Option V)
  | 0, _, _, _ => throw .outOfFuel
  | n + 1, ty, t, vs => do
    let term ← termOf p t
    match term.kind with
    | .enumVariant k => pure (some (sem.mkData ty k vs))
    | .struct => pure (some (sem.mkData ty 0 vs))
    | .decl flags (some (.external _)) _ =>
      if flags.isMulti then throw (.unsupported s!"multi constructor {term.name}") else
      let (st, tr) ← get
      match sem.ctor term vs st with
      | .ok (v, st') => do set (st', tr); pure (some v)
      | .fail => if flags.isPartial then pure none else throw (.infallibleFailed term.name)
      | .unmodeled w => throw (.unmodeled w)
    | .decl flags (some .internal) _ =>
      if flags.isMulti then throw (.unsupported s!"multi constructor {term.name}") else
      let (st, _) ← get
      let rules := p.rulesOf t
      match ← selectRuleI n term rules vs (rootExt p sem st rules vs) with
      | none => if flags.isPartial then pure none else throw (.noRule term.name)
      | some (r, env) => do
        match ← evalExprI n r.rhs env with
        | some v => do fire r.id; pure (some v)
        | none => pure none
    | _ => throw (.malformed s!"term {term.name} has no constructor")
/-- Match phase of one rule: argument patterns, then the if-lets. -/
def matchRuleI : Nat → Rule → List V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | n + 1, r, vs => do
    let (st, _) ← get
    match ← matchArgs p sem st r.args vs (Array.replicate r.vars.length none) with
    | none => pure none
    | some env => matchIfLetsI n r.iflets env
def matchIfLetsI : Nat → List IfLet → Env V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure (some env)
  | n + 1, il :: ils, env => do
    match ← evalExprI n il.rhs env with
    | none => pure none
    | some v =>
      let (st, _) ← get
      match ← matchPat p sem st il.lhs v env with
      | none => pure none
      | some env' => matchIfLetsI n ils env'
/-- Try one rule; on failure restore the state (the match phase is pure). -/
def tryRuleI : Nat → Rule → List V → M σ (Option (Env V))
  | 0, _, _ => throw .outOfFuel
  | n + 1, r, vs => do
    let saved ← get
    match ← matchRuleI n r vs with
    | some env => pure (some env)
    | none => do set saved; pure none
/-- Rules of the same priority as a chosen rule that also match (for `checkOverlap`). -/
def alsoMatchingI : Nat → List Rule → List V → M σ (List String)
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], _ => pure []
  | n + 1, r :: rs, vs => do
    let saved ← get
    let m ← matchRuleI n r vs
    set saved
    let rest ← alsoMatchingI n rs vs
    pure (if m.isSome then r.name :: rest else rest)
/-- The first matching rule in `ruleBefore` order. -/
def selectRuleI : Nat → Term → List Rule → List V → RootExt V → M σ (Option (Rule × Env V))
  | 0, _, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _, _ => pure none
  | n + 1, term, r :: rs, vs, rc => do
    let (st, _) ← get
    -- a rule whose argument patterns certainly fail is passed over with the fuel `tryRule`
    -- spends on it (`tryRule_skip`); `rc` is the first argument's extractor result
    if decide (2 ≤ n) && skipRuleR p sem st rc r vs then selectRuleI n term rs vs rc else
    match ← tryRuleI n r vs with
    | none => selectRuleI n term rs vs rc
    | some env =>
      if cfg.checkOverlap then do
        let sameClass := (splitClass r.prio rs).1
        let others ← alsoMatchingI n sameClass vs
        if others.isEmpty then pure (some (r, env))
        else throw (.ambiguous term.name (r.name :: others))
      else pure (some (r, env))
end

theorem tryRule_skip (n : Nat) (r : Rule) (vs : List V) (s : σ × Array RuleId) (hn : 2 ≤ n)
    (h : skipRule p sem s.1 r vs = true) : tryRule p sem cfg n r vs s = .ok (none, s) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨st, tr⟩ := s
  have hm := matchArgs_of_skipRule p sem st r vs h
  simp only [tryRule, matchRule]
  simp [hm, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure,
    liftM, monadLift, MonadLift.monadLift, StateT.lift, set, StateT.set, Except.bind, Except.pure]

theorem tryRule_restores (n : Nat) (r : Rule) (vs : List V) (s s' : σ × Array RuleId)
    (h : tryRule p sem cfg n r vs s = .ok (none, s')) : s' = s := by
  cases n with
  | zero => simp [tryRule, throw, throwThe, MonadExceptOf.throw, StateT.lift, bind,
      Except.bind] at h
  | succ m =>
    simp only [tryRule, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
      Except.bind, Except.pure] at h
    revert h
    cases matchRule p sem cfg m r vs s with
    | error e => intro h; cases h
    | ok x =>
      obtain ⟨o, s2⟩ := x
      cases o with
      | none =>
        simp [set, StateT.set, StateT.bind, bind, Except.bind, pure, StateT.pure, Except.pure]
        exact fun h => h.symm
      | some env => simp [StateT.pure, pure, Except.pure]

theorem interpI_eq (n : Nat) :
    (∀ e env, evalExprI p sem cfg n e env = evalExpr p sem cfg n e env) ∧
    (∀ es env, evalArgsI p sem cfg n es env = evalArgs p sem cfg n es env) ∧
    (∀ bs env, evalBindsI p sem cfg n bs env = evalBinds p sem cfg n bs env) ∧
    (∀ ty t vs, applyTermI p sem cfg n ty t vs = applyTerm p sem cfg n ty t vs) ∧
    (∀ r vs, matchRuleI p sem cfg n r vs = matchRule p sem cfg n r vs) ∧
    (∀ ils env, matchIfLetsI p sem cfg n ils env = matchIfLets p sem cfg n ils env) ∧
    (∀ r vs, tryRuleI p sem cfg n r vs = tryRule p sem cfg n r vs) ∧
    (∀ rs vs, alsoMatchingI p sem cfg n rs vs = alsoMatching p sem cfg n rs vs) ∧
    (∀ term rs vs rc (s : σ × Array RuleId), RootOkL p sem s.1 vs rc →
      selectRuleI p sem cfg n term rs vs rc s = selectRule p sem cfg n term rs vs s) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e env; cases e <;> simp only [evalExprI, evalExpr, h1, h2, h3, h4] <;> rfl
    · intro es env; cases es <;> simp only [evalArgsI, evalArgs, h1, h2] <;> rfl
    · intro bs env; cases bs <;> simp only [evalBindsI, evalBinds, h1, h3] <;> rfl
    · intro ty t vs
      simp only [applyTermI, applyTerm, h1]
      congr 1
      funext term
      cases term.kind with
      | decl flags ctor ex =>
        cases ctor with
        | none => rfl
        | some c =>
          cases c with
          | external f => rfl
          | internal =>
            simp only
            split
            · rfl
            · funext s
              obtain ⟨st, tr⟩ := s
              simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
                Except.pure, Except.bind]
              rw [h9 _ _ _ _ (st, tr) (rootExt_ok p sem st _ vs)]
      | _ => rfl
    · intro r vs; simp only [matchRuleI, matchRule, h6] <;> rfl
    · intro ils env; cases ils <;> simp only [matchIfLetsI, matchIfLets, h1, h6] <;> rfl
    · intro r vs; simp only [tryRuleI, tryRule, h5] <;> rfl
    · intro rs vs; cases rs <;> simp only [alsoMatchingI, alsoMatching, h5, h8] <;> rfl
    · intro term rs vs rc s hrc
      cases rs with
      | nil => rfl
      | cons r rs =>
        obtain ⟨st, tr⟩ := s
        simp only [selectRuleI, selectRule, h7, h8]
        simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure,
          Except.bind, Except.pure]
        rw [skipRuleR_eq p sem st rc r vs hrc]
        by_cases hk : (decide (2 ≤ n) && skipRule p sem st r vs) = true
        · have hn : 2 ≤ n := by simp_all
          have hs : skipRule p sem st r vs = true := by simp_all
          simp only [hk, ite_true]
          rw [tryRule_skip p sem cfg n r vs (st, tr) hn hs, h9 _ _ _ _ _ hrc]
        · simp only [hk, Bool.false_eq_true, ↓reduceIte, StateT.bind]
          cases ht : tryRule p sem cfg n r vs (st, tr) with
          | error e => rfl
          | ok x =>
            obtain ⟨o, s'⟩ := x
            cases o with
            | none =>
              have := tryRule_restores p sem cfg n r vs (st, tr) s' ht
              subst this
              exact h9 _ _ _ _ _ hrc
            | some env => rfl

/-- The compiled interpreter passes over the rules `skipRule` rejects. -/
@[csimp] theorem applyTerm_eq_applyTermI : @applyTerm = @applyTermI := by
  funext V σ p sem cfg n ty t vs
  exact ((interpI_eq p sem cfg n).2.2.2.1 ty t vs).symm

end Interp

/-- `Interp.run` on the compiled interpreter (`Interp.applyTermI`). -/
def Interp.runI {V σ : Type} (p : Program) (sem : Sem V σ) (cfg : Config) (term : String)
    (args : List V) (st : σ) : Except Err (RunResult V σ) := do
  let some t := p.termByName? term | throw (.malformed s!"unknown term {term}")
  let (v, st', tr) ← (Interp.applyTermI p sem cfg cfg.fuel t.ret t.id args).run (st, #[])
  pure ⟨v, st', tr.toList⟩

@[csimp] theorem Interp.run_eq_runI : @Interp.run = @Interp.runI := by
  funext V σ p sem cfg term args st
  simp only [Interp.run, Interp.runI, Interp.applyTerm_eq_applyTermI]

/-!
## Multi terms

`decl multi` terms (the mid-end's `simplify`, `simplify_skeleton`, `truthy`, and the extern
multi-extractors `inst_data_value`, ...) return every result of every matching rule. The
generated Rust (`cranelift-isle` `codegen.rs`, `serialize.rs`, `trie_again.rs`) pushes each
result into a `returns` vector and consumes a multi-extractor or multi-constructor call by
looping over the values of its iterator. Multi terms cannot have rule priorities
(`sema.rs`: "Cannot set rule priorities in multi-terms"), and may only be used by other multi
terms.

`runMulti` follows that model:

* **Rules.** Every rule of the multi term is tried, in `ruleBefore` order (priority descending,
  then source order; for multi terms, which have priority 0, this is source order). Every
  match contributes its results.
* **Multi-extractors** (`MultiSem.extractMulti`) yield a list of matches, each the list of the
  term's argument values; a pattern using one matches once per yielded value (a loop). Every
  combination of choices, left to right through the argument patterns and then the if-lets,
  gives one match (one environment), in that nested order.
* **Multi-constructors** used in an expression (`truthy`, internal, or an extern one via
  `MultiSem.ctorMulti`) give one alternative per value; an expression's alternatives are the
  combinations of its arguments' alternatives, left to right.
* **Single terms** reached from a multi rule use `Interp.applyTerm` unchanged. A partial term
  failing gives no alternative (`none`: in an if-let, the rule does not match). The generated
  code of a multi term never uses `?`, so a failing partial constructor on a right-hand side
  does not occur.
* **State.** The embedding state is threaded through the whole call and not restored after
  failed matches: the generated Rust does not roll the `Context` back either. (Single terms
  keep their own restore-on-failed-match behaviour.)
* **Trace.** One entry per contributed result, after its right-hand side is evaluated.

**Deviation from the generated Rust (result order and count).** The generated code evaluates
the rules in a decision-tree order (`serialize.rs`) that interleaves rules and loops, and it
stops a call after `MAX_ISLE_RETURNS = 8` results (`cranelift/codegen/src/opts.rs`). `runMulti`
returns *all* results in rule order. So the multiset of results is the same when Cranelift
produces fewer than 8, and in general Cranelift's results are a sub-multiset (same rules, same
values), in another order. A mid-end that wants Cranelift's budget truncates.
-/

/-- Semantics of an embedding with multi terms: `Sem` plus the extern multi-extractors and
multi-constructors. -/
structure MultiSem (V σ : Type) extends Sem V σ where
  /-- Extern multi-extractor of `term`: the values its Rust iterator yields for the input, in
  iteration order, each as the list of the term's argument values. -/
  extractMulti : Term → V → σ → ExtResult (List (List V))
  /-- Extern multi-constructor of `term` (the mid-end unit has none). -/
  ctorMulti : Term → List V → σ → ExtResult (List V × σ) :=
    fun t _ _ => .unmodeled s!"multi constructor {t.name}"

namespace Interp

/-- `List.flatMap` in a monad, left to right. -/
def bindAll {m : Type → Type} [Monad m] {α β : Type} (f : α → m (List β)) :
    List α → m (List β)
  | [] => pure []
  | a :: as => do
    let bs ← f a
    let cs ← bindAll f as
    pure (bs ++ cs)

variable {V σ : Type} (p : Program) (msem : MultiSem V σ) (cfg : Config)

mutual
/-- All matches of `pat` against `v` extending `env`, in loop order (multi-extractors
yield several). -/
def matchPatN (st : σ) : Pattern → V → Env V → Except Err (List (Env V))
  | .bind _ x sub, v, env =>
    if x < env.size then matchPatN st sub v (env.set! x (some v))
    else throw (.malformed s!"variable {x} out of range")
  | .var _ x, v, env =>
    match env[x]? with
    | some (some w) => pure (if msem.eq v w then [env] else [])
    | _ => throw (.malformed s!"unbound variable {x}")
  | .constBool _ b, v, env => pure (if msem.eq v (msem.bool b) then [env] else [])
  | .constInt ty i, v, env => pure (if msem.eq v (msem.int ty i) then [env] else [])
  | .constPrim ty n, v, env =>
    match msem.prim ty n with
    | some c => pure (if msem.eq v c then [env] else [])
    | none => throw (.unmodeled s!"constant ${n}")
  | .wildcard _, _, env => pure [env]
  | .and _ ps, v, env => matchAllN st ps v env
  | .term ty t args, v, env => do
    let term ← termOf p t
    match term.kind with
    | .enumVariant k =>
      match msem.unData ty v with
      | some (k', fs) => if k == k' then matchArgsN st args fs env else pure []
      | none => throw (.malformed s!"value is not of type {p.typeName ty} (term {term.name})")
    | .struct =>
      match msem.unData ty v with
      | some (_, fs) => matchArgsN st args fs env
      | none => throw (.malformed s!"value is not of type {p.typeName ty} (term {term.name})")
    | .decl flags _ (some (.external _ infallible)) =>
      if flags.isMulti then
        match msem.extractMulti term v st with
        | .ok fss => bindAll (fun fs => matchArgsN st args fs env) fss
        | .fail => pure []
        | .unmodeled w => throw (.unmodeled w)
      else
        match msem.extract term v st with
        | .ok fs => matchArgsN st args fs env
        | .fail => if infallible then throw (.infallibleFailed term.name) else pure []
        | .unmodeled w => throw (.unmodeled w)
    | _ => throw (.malformed s!"term {term.name} has no extern extractor (unexpanded pattern)")
/-- Every pattern against the same value (`and`), all combinations. -/
def matchAllN (st : σ) : List Pattern → V → Env V → Except Err (List (Env V))
  | [], _, env => pure [env]
  | q :: qs, v, env => do
    let envs ← matchPatN st q v env
    bindAll (fun e => matchAllN st qs v e) envs
/-- Patterns against values pointwise, all combinations. -/
def matchArgsN (st : σ) : List Pattern → List V → Env V → Except Err (List (Env V))
  | [], [], env => pure [env]
  | q :: qs, w :: ws, env => do
    let envs ← matchPatN st q w env
    bindAll (fun e => matchArgsN st qs ws e) envs
  | _, _, _ => throw (.malformed "arity mismatch in pattern")
end

mutual
/-- The alternatives of an expression in a multi rule (one per combination of multi-term
values; none if a partial term fails). -/
def evalExprN : Nat → Expr → Env V → M σ (List V)
  | 0, _, _ => throw .outOfFuel
  | _ + 1, .var _ x, env =>
    match env[x]? with
    | some (some v) => pure [v]
    | _ => throw (.malformed s!"unbound variable {x}")
  | _ + 1, .constBool _ b, _ => pure [msem.bool b]
  | _ + 1, .constInt ty i, _ => pure [msem.int ty i]
  | _ + 1, .constPrim ty n, _ =>
    match msem.prim ty n with
    | some c => pure [c]
    | none => throw (.unmodeled s!"constant ${n}")
  | n + 1, .let _ binds body, env => do
    let envs ← evalBindsN n binds env
    bindAll (fun e => evalExprN n body e) envs
  | n + 1, .term ty t args, env => do
    let argss ← evalArgsN n args env
    bindAll (fun vs => applyTermN n ty t vs) argss
/-- Alternatives of an argument list: every combination, left to right. -/
def evalArgsN : Nat → List Expr → Env V → M σ (List (List V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], _ => pure [[]]
  | n + 1, e :: es, env => do
    let vs ← evalExprN n e env
    bindAll (fun v => do
      let rests ← evalArgsN n es env
      pure (rests.map (v :: ·))) vs
/-- Alternatives of `let*` bindings. -/
def evalBindsN : Nat → List (VarId × TypeId × Expr) → Env V → M σ (List (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure [env]
  | n + 1, (x, _, e) :: bs, env => do
    let vs ← evalExprN n e env
    bindAll (fun v =>
      if x < env.size then evalBindsN n bs (env.set! x (some v))
      else throw (.malformed s!"variable {x} out of range")) vs
/-- Apply term `t` in a multi context: multi terms give all their values, single terms at
most one (`Interp.applyTerm`). -/
def applyTermN : Nat → TypeId → TermId → List V → M σ (List V)
  | 0, _, _, _ => throw .outOfFuel
  | n + 1, ty, t, vs => do
    let term ← termOf p t
    match term.kind with
    | .decl flags (some .internal) _ =>
      if flags.isMulti then do
        let rs ← applyMulti n term (p.rulesOf t) vs
        pure (rs.map (·.2))
      else do
        let v ← applyTerm p msem.toSem cfg n ty t vs
        pure v.toList
    | .decl flags (some (.external _)) _ =>
      if flags.isMulti then do
        let (st, tr) ← get
        match msem.ctorMulti term vs st with
        | .ok (ws, st') => do set (st', tr); pure ws
        | .fail => pure []
        | .unmodeled w => throw (.unmodeled w)
      else do
        let v ← applyTerm p msem.toSem cfg n ty t vs
        pure v.toList
    | _ => do
      let v ← applyTerm p msem.toSem cfg n ty t vs
      pure v.toList
/-- Every result of every rule in `rs` (in order) on `vs`, with the rule that produced it. -/
def applyMulti : Nat → Term → List Rule → List V → M σ (List (RuleId × V))
  | 0, _, _, _ => throw .outOfFuel
  | _ + 1, _, [], _ => pure []
  | n + 1, term, r :: rs, vs => do
    let (st, _) ← get
    let envs ← matchArgsN p msem st r.args vs (Array.replicate r.vars.length none)
    let envs ← bindAll (fun env => matchIfLetsN n r.iflets env) envs
    let here ← bindAll (fun env => do
      let ws ← evalExprN n r.rhs env
      bindAll (fun w => do fire r.id; pure [(r.id, w)]) ws) envs
    let rest ← applyMulti n term rs vs
    pure (here ++ rest)
/-- If-lets of a multi rule: all environments that pass them, in loop order. -/
def matchIfLetsN : Nat → List IfLet → Env V → M σ (List (Env V))
  | 0, _, _ => throw .outOfFuel
  | _ + 1, [], env => pure [env]
  | n + 1, il :: ils, env => do
    let vs ← evalExprN n il.rhs env
    bindAll (fun v => do
      let (st, _) ← get
      let envs ← matchPatN p msem st il.lhs v env
      bindAll (fun e => matchIfLetsN n ils e) envs) vs
end

end Interp

/-- Result of interpreting a multi term: every result with the rule that produced it (in
rule order), the final embedding state, and the fired rules (one entry per result, nested
single-term rules included) in evaluation order. -/
structure MultiResult (V σ : Type) where
  values : List (RuleId × V)
  state : σ
  trace : List RuleId

/-- Interpret the multi term `t` (an internal multi constructor of `p`) on `args` from state
`st`. -/
def Interp.runMultiTerm {V σ : Type} (p : Program) (msem : MultiSem V σ) (cfg : Config)
    (t : Term) (args : List V) (st : σ) : Except Err (MultiResult V σ) := do
  match t.kind with
  | .decl flags (some .internal) _ =>
    if !flags.isMulti then throw (.malformed s!"{t.name} is not a multi term") else
    let (vs, st', tr) ← (Interp.applyMulti p msem cfg cfg.fuel t (p.rulesOf t.id) args).run
      (st, #[])
    pure ⟨vs, st', tr.toList⟩
  | _ => throw (.malformed s!"{t.name} has no internal constructor")

/-- Interpret the multi term named `term` on `args` from state `st`. -/
def Interp.runMulti {V σ : Type} (p : Program) (msem : MultiSem V σ) (cfg : Config)
    (term : String) (args : List V) (st : σ) : Except Err (MultiResult V σ) := do
  let some t := p.termByName? term | throw (.malformed s!"unknown term {term}")
  Interp.runMultiTerm p msem cfg t args st

end Isle
