import Lean
import FV.Clif.Syntax

/-!
# Tactics for the rule proofs

`opt_destruct`: split every hypothesis that is an `∃`, `∧` or `∨` (the last into several
goals), repeatedly, then `subst` every variable equation. Used after unfolding a rule's
left-hand side relation (`ArgsRel`), whose existentials must become context variables before
later equations (e.g. `d = .data …` for an `InstructionData` bound earlier) can be
substituted.
-/

namespace Opt.Proof

open Lean Meta Elab Tactic

/-- One `cases` on the first `∃`/`∧`/`∨`/`False` hypothesis, or on an equation between two
`Clif.Val` constructors (dependent unification: `⟨t, b⟩ = ⟨t', b'⟩` substitutes the type and
the bits where they are variables; `simp`'s `Val.mk.injEq` would leave a `HEq` that `simp_all`
loses), if any. -/
def destructStep (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← whnfR (← instantiateMVars d.type)
    if t.isAppOfArity ``Exists 2 || t.isAppOfArity ``And 2 || t.isAppOfArity ``Or 2 ||
        t.isConstOf ``False then
      let subgoals ← g.cases d.fvarId
      return some (subgoals.toList.map (·.mvarId))
    if let some (ty, l, r) := t.eq? then
      if ty.isConstOf `Clif.Val && l.isAppOfArity `Clif.Val.mk 2 && r.isAppOfArity `Clif.Val.mk 2 then
        if let some subgoals ← observing? (g.cases d.fvarId) then
          return some (subgoals.toList.map (·.mvarId))
  return none

/-- Destructure until no `∃`/`∧`/`∨` hypothesis is left (at most `fuel` steps per goal). -/
partial def destructAll (fuel : Nat) (g : MVarId) : MetaM (List MVarId) := do
  if fuel = 0 then return [g]
  match ← destructStep g with
  | none => return [g]
  | some gs => return (← gs.mapM (destructAll (fuel - 1))).flatten

elab "opt_destruct" : tactic => do
  let gs ← getGoals
  let mut out : List MVarId := []
  for g in gs do
    out := out ++ (← destructAll 1000 g)
  setGoals out

end Opt.Proof

namespace Opt.Proof
open Lean Meta Elab Tactic

/-- Marker: the model facts of a pair of hypotheses with key `h` were added (`opt_model`;
a number, so that `simp_all` leaves it alone). -/
def OptSeen (_h : Nat) : Prop := True

/-- The `(state, class)` of a class-value term `den st x` (a local applied to two arguments). -/
def denKey? (e : Expr) : Option (Expr × Expr) :=
  if e.getAppFn.isFVar && e.getAppNumArgs == 2 then some (e.getArg! 0, e.getArg! 1) else none

/-- For every hypothesis `h₂ : den st x = some c` and every hypothesis `h₁` about the same
`(st, x)` — a node `i ∈ G.enodes st x` (`GraphOk.node_val`) or a type
`G.typeOf st x = some t` (`GraphOk.type_val`) — add `lemma hG h₁ h₂` unless the pair (`h₁`'s
type, the left-hand side of `h₂`) is marked `OptSeen`; then mark it. Pairs are matched on the
syntax of `(st, x)` first, so only well-typed applications are elaborated. -/
def addPairFacts (hG : Expr) : TacticM Bool := withMainContext do
  let mut added := false
  let lctx ← getLCtx
  let mut seen : Array Nat := #[]
  let mut dens : Array (Expr × Expr × LocalDecl × Expr) := #[]
  let mut facts : Array (Name × Expr × Expr × LocalDecl × Expr) := #[]
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``OptSeen 1 then
      if let some k := t.appArg!.rawNatLit? then seen := seen.push k
      else if let some k := (t.appArg!.nat?) then seen := seen.push k
    else if let some (_, l, _) := t.eq? then
      if l.isAppOfArity `Isle.Opt.EGraph.typeOf 4 then
        facts := facts.push (`Opt.Proof.GraphOk.type_val, l.getArg! 2, l.getArg! 3, d, t)
      else if let some (st, x) := denKey? l then
        dens := dens.push (st, x, d, l)
    else if t.isAppOfArity ``Membership.mem 5 then
      let c := t.getArg! 3
      if c.isAppOfArity `Isle.Opt.EGraph.enodes 4 then
        facts := facts.push (`Opt.Proof.GraphOk.node_val, c.getArg! 2, c.getArg! 3, d, t)
  for (lem, st, x, d1, t1) in facts do
    for (st', x', d2, l2) in dens do
      unless st == st' && x == x' do continue
      let key := (mixHash t1.hash l2.hash).toNat
      if seen.contains key then continue
      let pf? ← observing? (mkAppM lem #[hG, d1.toExpr, d2.toExpr])
      if let some pf := pf? then
        let ty ← instantiateMVars (← inferType pf)
        seen := seen.push key
        let g ← getMainGoal
        let (_, g) ← (← g.assert (← mkFreshUserName `hsem) ty pf).intro1P
        let mark := mkApp (mkConst ``OptSeen) (mkNatLit key)
        let (_, g) ← (← g.assert (← mkFreshUserName `hseen) mark (mkConst ``True.intro)).intro1P
        replaceMainGoal [g]
        added := true
  return added

/-- `opt_model hG`: add the graph model's facts for every node of a class whose value is a
hypothesis `den s x = some c` (`GraphOk.node_val`: the node evaluates to `c`) and for every
class type (`GraphOk.type_val`: `c.ty` is the class type). Fails if nothing new was added.
(Pairs, not `∀ c, den s x = some c → …` facts: `simp_all` loses the latter once the class value
becomes known.) -/
elab "opt_model " hG:term : tactic => withMainContext do
  let hGe ← elabTerm hG none
  let added ← addPairFacts hGe
  unless added do throwError "opt_model: nothing to add"

end Opt.Proof

namespace Opt.Proof
open Lean Meta Elab Tactic

/-- `opt_rw_lhs`: for a goal `l = r`, rewrite `l` with a hypothesis `h : l = c` (syntactically
the same left-hand side). -/
elab "opt_rw_lhs" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, l, _) := t.eq? | throwError "opt_rw_lhs: goal is not an equation"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    if let some (_, l', _) := dt.eq? then
      if l' == l then
        let r ← g.rewrite t d.toExpr
        let g' ← g.replaceTargetEq r.eNew r.eqProof
        replaceMainGoal (g' :: r.mvarIds)
        return
  throwError "opt_rw_lhs: no hypothesis for {l}"

end Opt.Proof

namespace Opt.Proof

/-- A vector type refutes a hypothesis `t.isVec = false` (closes the vector cases of
`opt_cases_ty`). -/
theorem ty_isVec_vec_elim {s : Clif.VShape} {P : Prop} (h : (Clif.Ty.vec s).isVec = false) : P :=
  nomatch h

open Lean Meta Elab Tactic

/-- Close `g` if it has a hypothesis `(Ty.vec s).isVec = false`. -/
def closeVecCase (g : MVarId) : MetaM Bool := g.withContext do
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let t ← instantiateMVars h.type
    if t.isAppOfArity ``Eq 3 && t.appArg!.isConstOf ``Bool.false then
      let l := t.appFn!.appArg!
      if l.isAppOfArity ``Clif.Ty.isVec 1 && l.appArg!.isAppOfArity ``Clif.Ty.vec 1 then
        g.assign (← mkAppOptM ``ty_isVec_vec_elim #[none, some (← g.getType), some h.toExpr])
        return true
  return false

/-- The width of a vector type is 64 or 128. -/
theorem vec_width_cases {s : Clif.VShape} {w : Nat} (h : (Clif.Ty.vec s).width = w) :
    w = 64 ∨ w = 128 := by
  subst h; exact Clif.VShape.width_eq s

/-- The case `Ty.vec s` (`s` a local shape) of a goal whose target reads `s` only through the
width `(Ty.vec s).width` (a bit-level goal): drop the hypotheses that read `s` otherwise,
generalize the width and split it into 64 and 128 (two goals instead of ten shapes). `none`
(state unchanged) when the goal is not of that form. -/
def vecWidthSplit (g : MVarId) (s : FVarId) : MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    g.withContext do
      let wE := mkApp (mkConst ``Clif.Ty.width) (mkApp (mkConst ``Clif.Ty.vec) (mkFVar s))
      let onlyWidth (e : Expr) : MetaM Bool := do
        return !((← kabstract (← instantiateMVars e) wE).containsFVar s)
      unless ← onlyWidth (← g.getType) do
        saved.restore; return none
      let mut drop := #[]
      for d in ← getLCtx do
        if d.isImplementationDetail || d.fvarId == s then continue
        let t ← instantiateMVars d.type
        unless t.containsFVar s do continue
        if ← onlyWidth t then continue
        if ← isProp t then drop := drop.push d.fvarId
        else
          saved.restore; return none
      let g ← g.tryClearMany drop
      let (fvs, g) ← g.revertAfter s
      let (gen, g) ← g.generalize #[{ expr := wE, xName? := `w, hName? := `hw }]
      let some hW := gen[1]? | throwError "vecWidthSplit: generalize"
      g.withContext do check (← g.getType)
      let hc ← g.withContext do mkAppM ``vec_width_cases #[mkFVar hW]
      let g ← g.assert `hwc (← g.withContext do inferType hc) hc
      let (hcv, g) ← g.intro1
      let subs ← g.cases hcv
      let mut out := []
      for sg in subs do
        let some heq := sg.fields[0]? | throwError "vecWidthSplit: cases"
        let g ← subst sg.mvarId heq.fvarId!
        let (_, g) ← g.introNP fvs.size
        -- the shape is now only read by the width equation: drop both
        let rest ← g.withContext do
          let mut ids := #[]
          for d in ← getLCtx do
            if !d.isImplementationDetail && d.fvarId != s &&
                (← instantiateMVars d.type).containsFVar s then ids := ids.push d.fvarId
          pure ids
        let g ← g.tryClearMany rest
        let g ← g.tryClear s
        out := out ++ [g]
      return some out
  catch _ =>
    saved.restore
    return none

/-- The scalar types: the cases of a type with `t.isVec = false`. -/
theorem _root_.Clif.Ty.scalar_cases (t : Clif.Ty) (h : t.isVec = false) :
    t = .i8 ∨ t = .i16 ∨ t = .i32 ∨ t = .i64 ∨ t = .i128 ∨ t = .f32 ∨ t = .f64 ∨ t = .f16 := by
  cases t <;> simp_all

/-- The width of a type is one of the five integer widths. -/
theorem ty_width_cases (t : Clif.Ty) :
    t.width = 8 ∨ t.width = 16 ∨ t.width = 32 ∨ t.width = 64 ∨ t.width = 128 := by
  cases t <;> simp [Clif.Ty.width]

/-- The width of a scalar type other than `i128`. -/
theorem ty_width_cases_scalar {t : Clif.Ty} (hv : t.isVec = false) (ht : t ≠ .i128) :
    t.width = 8 ∨ t.width = 16 ∨ t.width = 32 ∨ t.width = 64 := by
  cases t <;> simp_all [Clif.Ty.width]

/-- The width of an integer type other than `i128`. -/
theorem ty_width_cases_int {t : Clif.Ty} (hi : t.isInt = true) (ht : t ≠ .i128) :
    t.width = 8 ∨ t.width = 16 ∨ t.width = 32 ∨ t.width = 64 := by
  cases t <;> simp_all [Clif.Ty.width]

/-- `e` is `t.isVec = false`. -/
def isNotVecOf (t e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 && e.appArg!.isConstOf ``Bool.false &&
    e.appFn!.appArg! == mkApp (mkConst ``Clif.Ty.isVec) t

/-- `e` is `t.isInt = true`. -/
def isIntOf (t e : Expr) : Bool :=
  e.isAppOfArity ``Eq 3 && e.appArg!.isConstOf ``Bool.true &&
    e.appFn!.appArg! == mkApp (mkConst ``Clif.Ty.isInt) t

/-- `e` is `t ≠ .i128` or `¬t = .i128`. -/
def isNeI128Of (t e : Expr) : Bool :=
  let ne (e : Expr) := e.appFn!.appArg! == t && e.appArg!.isConstOf ``Clif.Ty.i128
  (e.isAppOfArity ``Ne 3 && ne e) ||
    (e.isAppOfArity ``Not 1 && e.appArg!.isAppOfArity ``Eq 3 && ne e.appArg!)

/-- `e` is a fact of the graph model (`i ∈ G.enodes st x`, `G.typeOf st x = some t`,
`den st x = some v`) or of the interpreter's evaluation (`StateT.run … = …`): `tyWidthSplit` may
drop it. -/
def isModelFact (e : Expr) : Bool :=
  (e.isAppOfArity ``Membership.mem 5 && (e.getArg! 3).isAppOf `Isle.Opt.EGraph.enodes) ||
    (e.isAppOfArity ``Eq 3 &&
      (let l := e.appFn!.appArg!
       l.isAppOf `Isle.Opt.EGraph.typeOf || l.isAppOf ``StateT.run || (denKey? l).isSome))

/-- Split `h : a₁ ∨ … ∨ aₙ` into `n` goals, each with its disjunct (the returned hypothesis). -/
partial def splitOr (g : MVarId) (h : FVarId) : MetaM (List (MVarId × FVarId)) := g.withContext do
  unless (← whnfR (← instantiateMVars (← h.getType))).isAppOfArity ``Or 2 do return [(g, h)]
  let mut out := []
  for sg in ← g.cases h do
    let some f := sg.fields[0]? | throwError "splitOr: cases"
    out := out ++ (← splitOr sg.mvarId f.fvarId!)
  return out

/-- A local `t : Ty` (`s`) of a goal whose target reads `t` only through its width `t.width` (a
bit-level goal): generalize the width and split it into 8, 16, 32, 64 and 128 (five goals instead
of eight scalar types and the vector shapes; 8 to 64 with hypotheses `t ≠ .i128` and
`t.isVec = false` or `t.isInt = true`). The other hypotheses that read `t` must be facts of the
graph model or of the evaluation (`isModelFact`), which are dropped; any other hypothesis can
refute a type (e.g. `¬t.isInt = true` refutes the width 8), and then the result is `none` (state
unchanged), as when the goal is not of that form. -/
def tyWidthSplit (g : MVarId) (s : FVarId) : MetaM (Option (List MVarId)) := do
  let saved ← saveState
  try
    g.withContext do
      let x := mkFVar s
      let wE := mkApp (mkConst ``Clif.Ty.width) x
      let onlyWidth (e : Expr) : MetaM Bool := do
        return !((← kabstract (← instantiateMVars e) wE).containsFVar s)
      unless ← onlyWidth (← g.getType) do
        saved.restore; return none
      let mut drop := #[]
      let mut hv := none
      let mut hi := none
      let mut ht := none
      for d in ← getLCtx do
        if d.isImplementationDetail || d.fvarId == s then continue
        let t ← instantiateMVars d.type
        unless t.containsFVar s do continue
        if ← onlyWidth t then continue
        if isNotVecOf x t then hv := some d.toExpr
        else if isIntOf x t then hi := some d.toExpr
        else if isNeI128Of x t then ht := some d.toExpr
        else unless isModelFact t do
          saved.restore; return none
        drop := drop.push d.fvarId
      -- the widths left by the dropped type premises, generalized together with the goal
      let hc ← match hv, hi, ht with
        | some a, _, some b => mkAppM ``ty_width_cases_scalar #[a, b]
        | _, some a, some b => mkAppM ``ty_width_cases_int #[a, b]
        | _, _, _ => mkAppM ``ty_width_cases #[x]
      let (_, g) ← (← g.assert `hwc (← inferType hc) hc).intro1P
      let g ← g.tryClearMany drop
      let (fvs, g) ← g.revertAfter s
      let (_, g) ← g.generalize #[{ expr := wE, xName? := `w, hName? := `hw }]
      g.withContext do check (← g.getType)
      let (ids, g) ← g.introNP fvs.size
      let some hcv := ids.back? | throwError "tyWidthSplit: intro"
      let mut out := []
      for (sg, heq) in ← splitOr g hcv do
        let g ← subst sg heq
        -- the type is now only read by the width equation: drop both
        let rest ← g.withContext do
          let mut ids := #[]
          for d in ← getLCtx do
            if !d.isImplementationDetail && d.fvarId != s &&
                (← instantiateMVars d.type).containsFVar s then ids := ids.push d.fvarId
          pure ids
        let g ← (← g.tryClearMany rest).tryClear s
        if (← g.getDecl).lctx.contains s then throwError "tyWidthSplit: type not cleared"
        out := out ++ [g]
      return some out
  catch _ =>
    saved.restore
    return none

/-- The cases of a local `t : Ty` (`s`) with a hypothesis `h : t.isVec = false`: the eight scalar
types (`Clif.Ty.scalar_cases`, substituted), no vector case. -/
def scalarCases (g : MVarId) (s : FVarId) (h : Expr) : MetaM (List MVarId) := g.withContext do
  let hc ← mkAppM ``Clif.Ty.scalar_cases #[mkFVar s, h]
  let (hsc, g) ← (← g.assert `hsc (← inferType hc) hc).intro1P
  (← splitOr g hsc).mapM fun (sg, heq) => subst sg heq

/-- `opt_cases_ty`: `cases` every local variable of type `Clif.Ty`, `Clif.VShape` (the shape of a
vector type, so that its width reduces to a numeral) or `Clif.IntCC`. A type that the target reads
only through its width is split on the width (`tyWidthSplit`); a type with a hypothesis
`t.isVec = false` is split into the scalar types only (`scalarCases`). Otherwise a vector case
`Ty.vec s` whose target reads `s` only through its width is split on the width
(`vecWidthSplit`), and `s` is split into the ten shapes in the remaining vector cases. -/
elab "opt_cases_ty" : tactic => do
  let rec go (g : MVarId) (fuel : Nat) : MetaM (List MVarId) := g.withContext do
    if fuel = 0 then return [g]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isConstOf `Clif.Ty || ty.isConstOf `Clif.VShape || ty.isConstOf `Clif.IntCC then
        let mut gs := none
        if ty.isConstOf `Clif.Ty then
          if let some ws ← tyWidthSplit g d.fvarId then
            gs := some ws
          else
            for h in ← getLCtx do
              if !h.isImplementationDetail && isNotVecOf d.toExpr (← instantiateMVars h.type) then
                gs := some (← scalarCases g d.fvarId h.toExpr)
                break
        if let some ws := gs then
          return (← ws.mapM (go · (fuel - 1))).flatten
        let mut out := []
        for sg in ← g.cases d.fvarId do
          if ← closeVecCase sg.mvarId then continue
          if ty.isConstOf `Clif.Ty && sg.ctorName == ``Clif.Ty.vec then
            if let some sf := sg.fields[0]? then
              if let some ws ← vecWidthSplit sg.mvarId sf.fvarId! then
                for w in ws do out := out ++ (← go w (fuel - 1))
                continue
          out := out ++ (← go sg.mvarId (fuel - 1))
        return out
    return [g]
  let gs ← getGoals
  let mut out := []
  for g in gs do out := out ++ (← go g 10)
  setGoals out

end Opt.Proof

namespace Opt.Proof
open Lean Meta Elab Tactic

/-- `opt_widths`: give every local `x : BitVec e` whose width `e` reduces to a numeral (after
`cases` on a `Clif.Ty`, `e` is `Ty.width .i32` etc.) the type `BitVec n`, so that `kbv` sees a
concrete width. In a goal at a vector type (`Ty.vec s`, `s` a shape after `opt_cases_ty`), the
widths `(Ty.vec s).width` elsewhere are also rewritten to numerals (`Ty.width` alone only reaches
`s.width`). -/
elab "opt_widths" : tactic => do
  let gs ← getGoals
  let mut out := []
  for g in gs do
    let mut g := g
    for d in (← g.getDecl).lctx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``BitVec 1 then
        let e := ty.appArg!
        if e.nat?.isSome || e.rawNatLit?.isSome then continue
        let e' ← g.withContext <| whnf e
        let some k := e'.rawNatLit? <|> e'.nat? | continue
        g ← g.replaceLocalDeclDefEq d.fvarId (mkApp (mkConst ``BitVec) (mkNatLit k))
    let hasVec ← g.withContext do
      let isVec (e : Expr) : Bool := (e.find? (·.isConstOf ``Clif.Ty.vec)).isSome
      let mut found := isVec (← instantiateMVars (← g.getType))
      for d in ← getLCtx do
        if !d.isImplementationDetail && isVec (← instantiateMVars d.type) then found := true
      pure found
    if hasVec then
      setGoals [g]
      evalTactic (← `(tactic| simp (config := { failIfUnchanged := false }) only
        [Clif.Ty.width, Clif.VShape.width, Clif.VShape.lanes,
          Clif.VShape.laneBits, Nat.reduceMul] at *))
      out := out ++ (← getGoals)
    else
      out := out ++ [g]
  setGoals out

end Opt.Proof

namespace Opt.Proof
open Lean Meta Elab Tactic

/-- `opt_guard tac`: run `tac`, turning a runtime exception (maximum recursion depth,
heartbeats) into an ordinary tactic failure, so that `first`/`try` can recover. -/
elab "opt_guard " t:tactic : tactic => do
  let s ← saveState
  tryCatchRuntimeEx (evalTactic t) fun e => do
    s.restore
    throwError "opt_guard: {e.toMessageData}"

end Opt.Proof

/-! ## `opt_subst_vars`: `subst_vars` without default-transparency `whnf`

`Lean.Meta.substVars` substitutes one variable per scan of the local context and restarts; on each
scan `subst` puts both sides of every equation into `whnf` at default transparency. In a rule proof
the context holds the interpreter's evaluation (`hev : StateT.run (evalExprN …) … = …`), whose
`whnf` runs the interpreter again on every scan (`ok_rule_icmp_41`: 48% of its heartbeats, in
`rule_lhs`). These definitions are those of `FV/Backend/Proof/FastSubst.lean` (`FV.Opt` does not
import the backend): `Lean.Meta.substVars` with the same scan order, choices and hypothesis
handling, and `whnfR` instead of `whnf` of the equation sides. Purely syntactic versions changed
which hypotheses `rename_i` names in `RuleSkeleton5`. -/

namespace Opt.Proof.FastSubst

open Lean Meta

/-- `Lean.Meta.substEq` with `whnfR` instead of `whnf` of the sides. -/
def substEq (mvarId : MVarId) (hFVarId : FVarId) : MetaM MVarId := do
  let (hFVarId, mvarId) ← heqToEq mvarId hFVarId
  mvarId.withContext do
    let localDecl ← hFVarId.getDecl
    let error {α} _ : MetaM α := throwTacticEx `subst mvarId
      m!"invalid equality proof, it is not of the form (x = t) or (t = x){indentExpr localDecl.type}"
    let some (_, lhs, rhs) ← matchEq? localDecl.type | error ()
    let substReduced (newType : Expr) (symm : Bool) : MetaM MVarId := do
      let mvarId ← mvarId.assert localDecl.userName newType (mkFVar hFVarId)
      let (hFVarId', mvarId) ← mvarId.intro1P
      let mvarId ← mvarId.clear hFVarId
      return (← substCore mvarId hFVarId' (symm := symm) (tryToSkip := true)).2
    let rhs' ← whnfR rhs
    if rhs'.isFVar then
      if rhs != rhs' then substReduced (← mkEq lhs rhs') true
      else return (← substCore mvarId hFVarId (symm := true) (tryToSkip := true)).2
    else
      let lhs' ← whnfR lhs
      if lhs'.isFVar then
        if lhs != lhs' then substReduced (← mkEq lhs' rhs) false
        else return (← substCore mvarId hFVarId (symm := false) (tryToSkip := true)).2
      else error ()

/-- `Lean.Meta.subst` with `substEq` above. -/
partial def subst (mvarId : MVarId) (h : FVarId) : MetaM MVarId :=
  mvarId.withContext do
    let type ← h.getType
    match (← matchEq? type) with
    | some _ => substEq mvarId h
    | none => match (← matchHEq? type) with
      | some _ =>
        let (h', mvarId') ← heqToEq mvarId h
        if mvarId == mvarId' then substVar mvarId h else subst mvarId' h'
      | none => substVar mvarId h

/-- One substitution, as `Lean.Meta.substSomeVar?`. -/
def substSomeVar? (mvarId : MVarId) : MetaM (Option MVarId) := mvarId.withContext do
  for localDecl in (← getLCtx) do
    if let some mvarId ← observing? (subst mvarId localDecl.fvarId) then
      return some mvarId
  return none

/-- `Lean.Meta.substVars` with `substEq` above. -/
partial def substVars (g : MVarId) : MetaM MVarId := do
  match ← substSomeVar? g with
  | some g' => substVars g'
  | none => return g

end Opt.Proof.FastSubst

open Lean Elab Tactic in
/-- `subst_vars` without default-transparency `whnf` of the equation sides
(`Opt.Proof.FastSubst.substVars`). -/
elab "opt_subst_vars" : tactic => do
  replaceMainGoal [← Opt.Proof.FastSubst.substVars (← getMainGoal)]
