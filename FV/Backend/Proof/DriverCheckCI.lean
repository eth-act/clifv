import FV.Backend.Proof.DriverCheckC
import FV.Backend.Proof.TryRegsC

/-!
# The recorded lowering with `lowerFunction`'s try data (#419 slice 3)

Since #419 slice 3 `lowerFunction` gives a `try_call`/`try_call_indirect` the data
`tryCallDataL f ctx` (`tryCallDataC`, or the typed `tryCallDataCI` for a `try_call_indirect` with
a float argument in a function with a non-integer extern). `lowTermCI`/`lowBlocksCI` are
`lowTermC`/`lowBlocksC` (`DriverCheckC.lean`) with it; the validator with the float operations
`lowerCheckTCF` runs them (`DriverCheckCF.lean`). Whenever `lowTermC` succeeds, `lowTermCI` gives
the same result (`lowTermCI_of_C`, `lowBlocksCI_of_C`). `lowTermC`, `lowBlocksC` and
`lowerCheckTC` are unchanged.
-/

namespace Backend.Proof.Driver

open Backend Backend.Proof

/-- **The lowering of a terminator with `lowerFunction`'s try data** (`lowTermC` with
`tryCallDataL f ctx`). -/
def lowTermCI (f : Clif.Function) (ctx : Ctx) (tcall : TermCallF) (ycall : TryCallF) (ti : Nat)
    (t : Clif.Terminator) (tst : LState) (nl : Nat) :
    Option (V × List Label × Option TryLow × LState × Nat) :=
  match t with
  | .tryCall _ _ et | .tryCallIndirect _ _ et =>
    match tryCallDataL f ctx t, exnTableOpndC f et, tryTargets f et.dests nl with
    | .ok data, .ok (sig, items), some (targets, nl') =>
      match tryRegsOfC sig tst with
      | some (trs, st1) =>
        match tryInfoOf sig items targets with
        | some info =>
          match ycall ti data trs targets { st1 with emitted := #[] } with
          | .ok (some _, tst', _) => some (data, targets, some ⟨info, sig, items, trs, st1⟩, tst', nl')
          | _ => none
        | none => none
      | none => none
    | _, _, _ => none
  | t =>
    match termData (abiTerm f t), targetsOf f t nl with
    | .ok data, some (targets, nl') =>
      match tcall ti data t targets tst with
      | .ok (some _, tst', _) => some (data, targets, none, tst', nl')
      | _ => none
    | _, _ => none

/-- The lowering of the blocks `Bs` with `lowerFunction`'s try data (`lowBlocksC` over
`lowTermCI`). -/
def lowBlocksCI (f : Clif.Function) (ctx : Ctx) (call : StmtCall) (tcall : TermCallF)
    (ycall : TryCallF) : Nat → List Clif.Block → LState → Nat → Option (List BLow)
  | _, [], _, _ => some []
  | start, B :: Bs, st, nl =>
    match lowStmts call start B.body st with
    | none => none
    | some (sls, stE) =>
      let ti := start + B.body.length
      let tst : LState := { stE with emitted := #[] }
      match lowTermCI f ctx tcall ycall ti B.term tst nl with
      | some (data, targets, tl, tst', nl') =>
        (lowBlocksCI f ctx call tcall ycall (ti + 1) Bs { tst' with emitted := #[] } nl').map
          (⟨start, sls, data, targets, tst, tst', tl⟩ :: ·)
      | none => none

/-- `lowBlocksCI` recording the states without their class arrays (`lowBlocksCILite_eq`, #1057). -/
def lowBlocksCILite (f : Clif.Function) (ctx : Ctx) (call : StmtCall) (tcall : TermCallF)
    (ycall : TryCallF) : Nat → List Clif.Block → LState → Nat → Option (List BLow)
  | _, [], _, _ => some []
  | start, B :: Bs, st, nl =>
    match lowStmtsLite call start B.body st with
    | none => none
    | some (sls, stE) =>
      let ti := start + B.body.length
      let tst : LState := { stE with emitted := #[] }
      let ltst := liteSt tst
      match lowTermCI f ctx tcall ycall ti B.term tst nl with
      | some (data, targets, tl, tst', nl') =>
        let ltst' := liteSt tst'
        let ltl := tl.map liteTry
        (lowBlocksCILite f ctx call tcall ycall (ti + 1) Bs { tst' with emitted := #[] } nl').map
          (⟨start, sls, data, targets, ltst, ltst', ltl⟩ :: ·)
      | none => none

theorem lowBlocksCILite_eq (f : Clif.Function) (ctx : Ctx) (call : StmtCall) (tcall : TermCallF)
    (ycall : TryCallF) : ∀ (start : Nat) (Bs : List Clif.Block) (st : LState) (nl : Nat),
    lowBlocksCILite f ctx call tcall ycall start Bs st nl =
      (lowBlocksCI f ctx call tcall ycall start Bs st nl).map (·.map liteBL)
  | _, [], _, _ => rfl
  | start, B :: Bs, st, nl => by
    simp only [lowBlocksCILite, lowBlocksCI, lowStmtsLite_eq]
    cases lowStmts call start B.body st with
    | none => rfl
    | some p =>
      obtain ⟨sls, stE⟩ := p
      simp only [Option.map_some]
      cases lowTermCI f ctx tcall ycall (start + B.body.length) B.term { stE with emitted := #[] }
          nl with
      | none => rfl
      | some q =>
        obtain ⟨data, targets, tl, tst', nl'⟩ := q
        simp only [lowBlocksCILite_eq f ctx call tcall ycall _ Bs _ nl']
        cases lowBlocksCI f ctx call tcall ycall (start + B.body.length + 1) Bs
          { tst' with emitted := #[] } nl' <;> rfl

/-- **`lowTermCI` extends `lowTermC`.** -/
theorem lowTermCI_of_C {f : Clif.Function} {ctx : Ctx} {tcall : TermCallF} {ycall : TryCallF}
    {ti : Nat} {t : Clif.Terminator} {tst : LState} {nl : Nat}
    {r : V × List Label × Option TryLow × LState × Nat}
    (h : lowTermC f tcall ycall ti t tst nl = some r) :
    lowTermCI f ctx tcall ycall ti t tst nl = some r := by
  cases t with
  | tryCall fn args et =>
    simp only [lowTermC] at h
    simp only [lowTermCI]
    split at h
    · rename_i data sig items targets nl' hd he htt
      rw [tryCallDataL_of_C hd, he, htt]
      exact h
    · cases h
  | tryCallIndirect c args et =>
    simp only [lowTermC] at h
    simp only [lowTermCI]
    split at h
    · rename_i data sig items targets nl' hd he htt
      rw [tryCallDataL_of_C hd, he, htt]
      exact h
    · cases h
  | _ => exact h

/-- **`lowBlocksCI` extends `lowBlocksC`.** -/
theorem lowBlocksCI_of_C {f : Clif.Function} {ctx : Ctx} {call : StmtCall} {tcall : TermCallF}
    {ycall : TryCallF} : ∀ {start : Nat} {Bs : List Clif.Block} {st : LState} {nl : Nat}
    {bl : List BLow}, lowBlocksC f call tcall ycall start Bs st nl = some bl →
    lowBlocksCI f ctx call tcall ycall start Bs st nl = some bl
  | _, [], _, _, _, h => h
  | start, B :: Bs, st, nl, bl, h => by
    simp only [lowBlocksC] at h
    simp only [lowBlocksCI]
    cases hs : lowStmts call start B.body st with
    | none => rw [hs] at h; cases h
    | some q =>
      obtain ⟨sls, stE⟩ := q
      rw [hs] at h
      simp only at h ⊢
      cases ht : lowTermC f tcall ycall (start + B.body.length) B.term
          { stE with emitted := #[] } nl with
      | none => rw [ht] at h; cases h
      | some q =>
        obtain ⟨data, targets, tl, tst', nl'⟩ := q
        rw [ht] at h
        rw [lowTermCI_of_C ht]
        simp only at h ⊢
        cases hr : lowBlocksC f call tcall ycall (start + B.body.length + 1) Bs
            { tst' with emitted := #[] } nl' with
        | none => rw [hr] at h; cases h
        | some bl' =>
          rw [hr] at h
          rw [lowBlocksCI_of_C hr]
          exact h

end Backend.Proof.Driver
