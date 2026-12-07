import FV.E2E.ProductionPipelineWith
import FV.E2E.SemanticPipelineCheckTRIDefs
import FV.Link.ActualImage
import FV.Link.ExeInputDefs
import FV.Link.SemanticCompileTDefs

/-! # `lean-link`'s typed Stock route with the per-function pipeline shared: the definitions

The definitions `lean-link` runs on the typed Stock route. The module doc and the theorems that
relate them to `attemptT` are in `FV/Link/TypedStockShared.lean`. Kept free of proofs.
-/

set_option autoImplicit false
namespace Link.TypedStockShared
open E2E E2E.LinkCheck Backend

/-- `pipeTWithLowering` from the lowering's result `vr` (`pipeTWithLowering_from`). -/
def pipeTFrom (vr : Except String VCode) (stage : Clif.Function → VCode → VCode)
    (f : Clif.Function) (k : Nat) (base : BitVec 64) (o : Lean.Json) : Except String Art := do
  let vc ← vr
  let vcp ← prepare (stage f vc)
  let ra := raAnswer vcp o
  let af ← lowerAllocReady vcp ra
  let fa ← emitFunc k af
  let fb ← fa.layout
  pure ⟨k, vc, vcp, allocResult vcp (readyAnswer vcp ra), af, fa, fb, base⟩

/-- The artifact `a` loaded at `b`. -/
def artAt (b : BitVec 64) (a : Art) : Art := { a with base := b }

/-- Whether `lean-backend` compiled `g` with a Stock lowering other than `lowerFunction` (#691):
as it does, `lower` (the Stock routes, `lowerCheckedParameterCfgNI`'s chain) on a function
without `try_call` (`compileFileParameterCfgNIWhen`), and a different `VCode` from
`lowerFunction`'s (`Stock.D0.defaultLower`, `pipeCleanupT`'s); a function on which `lower`
fails takes `lowerFunction` in both. -/
def stockDiffersB (lower : Clif.Function → Except String VCode) (g : Clif.Function) : Bool :=
  !(g.blocks.any fun b => b.term.isTry) &&
    match lower g with
    | .error _ => false
    | .ok vc => match Stock.D0.defaultLower g with
      | .ok vl => !decide (vc = vl)
      | .error _ => true

/-- The cleanup pipeline's result at address `0` (`DeadCleanup.placedPar`'s). -/
def cleanupArt (fi : FnInput) : Except String Art := pipeCleanupT fi.func fi.k 0 (raJ fi.ra fi.j)

/-- **The Stock route's result at address `0`**: the pipeline from the Stock lowering, else
`lowerFunction`'s, both with the dead cleanup (`pipeProductionWith_eq`). -/
def stockArt (lower : ProductionLowering) (fi : FnInput) : Except String Art :=
  let f := fi.func
  let o := raJ fi.ra fi.j
  match pipeTFrom (lower f) cleanupStage f fi.k 0 o with
  | .ok a => .ok a
  | .error _ => pipeTFrom (Stock.D0.defaultLower f) cleanupStage f fi.k 0 o

/-- The lowering `lowerFunction` gave, read from the cleanup result `ac` when it has one. -/
def lowerOf (f : Clif.Function) (ac : Except String Art) : Except String VCode :=
  match ac with
  | .ok a => .ok a.vc
  | .error _ => Stock.D0.defaultLower f

/-- **One function's step on the typed Stock route**, from its cleanup result `ac`: whether its
units hold Stock code (`stockDiffersB`, `stockStep_fst`), the function, and the Stock route's
result at address `0` (`stockArt`, `stockStep_snd`): `ac` itself where the Stock lowering's code
is `lowerFunction`'s, so the Stock pipeline runs only where the two lowerings differ. -/
def stockStep (lower : ProductionLowering) (fi : FnInput) (ac : Except String Art) :
    Bool × Clif.Function × Except String Art :=
  let f := fi.func
  let o := raJ fi.ra fi.j
  let lv := lower f
  let dv := lowerOf f ac
  let differs := !(f.blocks.any fun b => b.term.isTry) &&
    match lv with
    | .error _ => false
    | .ok vc => match dv with
      | .ok vl => !decide (vc = vl)
      | .error _ => true
  let stock (vc : VCode) : Except String Art :=
    match pipeTFrom (.ok vc) cleanupStage f fi.k 0 o with
    | .ok a => .ok a
    | .error _ => ac
  let as := match lv with
    | .error _ => ac
    | .ok vc => match ac with
      | .ok a => if decide (a.vc = vc) then ac else stock vc
      | .error _ => stock vc
  (differs, f, as)

/-- `S` with the sizes of the results `A`. -/
def placedFrom (S : LinkSpec) (A : List (Except String Art)) : LinkSpec :=
  S.withSizes (A.map fun r => (getOk r).fb.words.size)

/-- `S` with the sizes of the steps' Stock results. -/
def placedStock (S : LinkSpec) (st : List (Bool × Clif.Function × Except String Art)) : LinkSpec :=
  S.withSizes (st.map fun s => (getOk s.2.2).fb.words.size)

/-- **The Stock route's results at the placed addresses**, from the steps' results at address `0`
(the link map looked up in a hash map; `stockRes_eq`). -/
def stockRes (SP : LinkSpec) (st : List (Bool × Clif.Function × Except String Art)) : Res :=
  let m := assocMap SP.input0.addrs
  st.map fun s => (s.2.1, s.2.2.map (artAt (BitVec.ofNat 64 ((m[s.2.1.name]?).getD 0))))

/-- **`attemptT` from the Stock route's results `R`** (`attemptTFrom_eq`): `attemptTFast` with
`R` for the pipeline's. -/
def attemptTFrom (SP : LinkSpec) (file0 : ByteArray) (R : Res) : Except String ByteArray :=
  if okRWithTSRI (productionStage true) (SP.input0.withDepth R) R then
    leanLinkWithResults SP file0 (fun _ => R)
  else .error SemanticCompilerWith.outOkTSMsg

/-- The names of the failing checks of `l`. -/
def failNames (l : List (String × Bool)) : List String := (l.filter (!·.2)).map (·.1)

/-- **The failing checks of `okRWithTS`** (#1108; `attemptTFrom`'s checks until #753, now
`stockFailsR`'s): the failing global checks of `okRWithTS` (`okRWithTSFast`'s form) as
`<global>`, then each function failing one of its per-function checks with those checks.
`stockFails_isEmpty`: empty exactly when `okRWithTS` holds. -/
def stockFails (SP : LinkSpec) (R : Res) : List (String × List String) :=
  let I := SP.input0.withDepth R
  let P := progOf R
  let T := tabOf R
  let C := LinkCtx.of I P T
  let X := LinkIdx.of P C.ents
  let SI := sigIdx P C.S
  let gl := failNames (globalChksWith C I P T)
  let rs := parMap (fun e => (e.1.name, failNames (staticChksWithTS (productionStage true) I e.1 e.2 ++
      linkChksWithTSX C X SI e.1 e.2))) R
  (if gl.isEmpty then [] else [("<global>", gl)]) ++ rs.filter (!·.2.isEmpty)

/-- **The failing checks of `attemptTFrom` over the invoked externs** (#1086): `stockFailsR` with
the checks of `okRWithTSRI` (`okRWithTSRIFast`'s form: `staticChksWithTSRI`, `linkChksWithTSXRI`).
`stockFailsRI_isEmpty`: empty exactly when they hold. -/
def stockFailsRI (SP : LinkSpec) (R : Res) : List (String × List String) :=
  let I := SP.input0.withDepth R
  let P := progOf R
  let T := tabOf R
  let C := LinkCtx.of I P T
  let X := LinkIdx.of P C.ents
  let SI := sigIdx P C.S
  let gl := failNames (globalChksWith C I P T)
  let rs := parMap (fun e => (e.1.name, failNames (staticChksWithTSRI (productionStage true) I e.1 e.2 ++
      linkChksWithTSXRI C X SI e.1 e.2))) R
  (if gl.isEmpty then [] else [("<global>", gl)]) ++ rs.filter (!·.2.isEmpty)

end Link.TypedStockShared
