import FV.E2E.LinkSiteTCR
import FV.E2E.OutFitsIDefs
import FV.Opt.Basic

/-! # The typed link checks over the externs a function invokes: the definitions the executables run

`indSigBI`, `indBCI`, `indOutFitsB`, `linkChksTSRI`, `indFastCI`, `linkChksWithTSXRI`, and the
equations `indFastCI_eq` and `linkChksWithTSXRI_of`, which the `@[csimp]` theorem
`okRWithTSRI_eq_fast` (`FV/E2E/SemanticPipelineCheckTRIDefs.lean`) is proved with. The module doc
and the soundness theorems are in `FV/E2E/LinkSiteTCRI.lean`.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof

set_option autoImplicit false

/-- **The indirect-call bound on a function of signature `t`** (`indBCI`): at most 8 register
parameters (`indSigB8`), or every signature of `sigs` with `t`'s parameter types has its
parameter purposes (the call puts the arguments where `t` expects them). -/
def indSigBI (sigs : List Clif.Signature) (t : Clif.Signature) : Bool :=
  match sigParamBytes t with
  | .ok b => decide (b.length ≤ 8) ||
      sigs.all fun s => !decide (Clif.AbiParam.tys t.params = Clif.AbiParam.tys s.params) ||
        decide (Clif.AbiParam.purposes s.params = Clif.AbiParam.purposes t.params)
  | .error _ => false

/-- **`indBC` with stack-passed parameters at the call sites' locations**: the functions of `P`
that `g` may enter through an address with a signature one of its indirect calls matches, or
that `g` declares with one's parameter types, pass `indSigBI`. -/
def indBCI (P : Clif.Program) (S : String → Option Nat) (g : Clif.Function) : Bool :=
  indFreeB g || P.funcs.all fun h => !(mayB S g h.name && indSigB g h) || indSigBI (indSigs g) h.sig

/-- **The stack-passed arguments of `g`'s indirect calls fit an outgoing area of `ib` bytes.** -/
def indOutFitsB (g : Clif.Function) (ib : Nat) : Bool :=
  (indSigs g).all fun s => outFitsB s ib

/-- **The link checks of `LinkSys.OkTRI`**: `linkChksTSR` with `outFits` over the invoked
externs (`outFitsIWithB`), `indBCI` for `indScope/indSig`, and `indOutFitsB`. -/
def linkChksTSRI (I : LinkInput) (P : Clif.Program) (T : List (Clif.Function × Art))
    (g : Clif.Function) (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  [("outFits", outFitsIWithB P.func? g fr.intBase),
   ("calleeFrame/slotFits",
     !calleeB P (fun n => I.syms.lookup n) g || ((!g.slots.isEmpty || fr.size == a.af.frameSize - clobberBytes a.af.saves) && slotFitsB g a)),
   ("callRegs/blrShape", allInsts a.vcp (siteB (siteOkCR P g))),
   ("declSig", g.externs.all fun e => match P.func? e.2.name with
      | some h => decide (e.2.sig = h.sig)
      | none => true),
   ("raCall/raBlr", raCallB T g a),
   ("indScope/indSig", indBCI P (fun n => I.syms.lookup n) g),
   ("retCls", retClsB g),
   ("indOutFits", indOutFitsB g fr.intBase)]

/-- **`indBCI` through the indices of `P`** (`linkChksWithTSXRI_of`): the functions `g` declares
(`M1`) and the candidate signatures `S3` of the others (as `indFastC`). -/
def indFastCI (ind : Bool) (q : Clif.Function → Bool) (M1 : List Clif.Function)
    (S3 : List Clif.Signature) (b : Clif.Signature → Bool) : Bool :=
  ind || (M1.all q && S3.all b)

/-- **`linkChksTSRI` with the program's scans indexed** (`linkChksWithTSXRI_of`). -/
def linkChksWithTSXRI (C : LinkCtx) (X : LinkIdx)
    (SI : Std.HashMap (List Clif.Ty) (List Clif.Signature)) (g : Clif.Function)
    (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  let Ds := declSet g
  let sigs := indSigs g
  let ind := indFreeB g
  let D := fun n => Ds.contains n
  let M1 := g.externs.flatMap fun e => X.byName.getD e.2.name []
  let cs := if ind then [] else sigCands SI sigs
  let S3 := cs.filter (indSigMatchSig sigs)
  (((linkChksWithTSXR C X SI g r).set 0 ("outFits", outFitsIWithB C.F g fr.intBase)).set 5
    ("indScope/indSig", indFastCI ind (fun h => !(mayWithB C.S ind D h.name && indSigWithB D sigs h) ||
      indSigBI sigs h.sig) M1 S3 (indSigBI sigs))) ++
    [("indOutFits", indOutFitsB g fr.intBase)]

theorem indFastCI_eq (P : Clif.Program) (E : List RaEnt) (S : String → Option Nat)
    (g : Clif.Function) :
    indFastCI (indFreeB g) (fun h => !(mayWithB S (indFreeB g) (fun n => (declSet g).contains n)
        h.name && indSigWithB (fun n => (declSet g).contains n) (indSigs g) h) ||
        indSigBI (indSigs g) h.sig)
      (g.externs.flatMap fun e => (LinkIdx.of P E).byName.getD e.2.name [])
      ((if indFreeB g = true then [] else sigCands (sigIdx P S) (indSigs g)).filter
        (indSigMatchSig (indSigs g))) (indSigBI (indSigs g)) =
      indBCI P S g := by
  obtain ⟨hM1, hD, -, -, hS1, hS2⟩ := candFacts P E S g _ _ _ _ _ rfl rfl rfl rfl rfl
  unfold indFastCI indBCI
  have e := allMay_eq (P := P)
    (may := fun h => mayWithB S (indFreeB g) (fun n => (declSet g).contains n) h.name &&
      indSigWithB (fun n => (declSet g).contains n) (indSigs g) h)
    (fun n => (declSet g).contains n) hM1 hD hS1 hS2 (indSigBI (indSigs g))
  rw [← e]
  simp only [declSet_contains]
  rfl

theorem linkChksWithTSXRI_of (I : LinkInput) (P : Clif.Program) (T : List (Clif.Function × Art))
    (g : Clif.Function) (r : Except String Art) :
    linkChksWithTSXRI (LinkCtx.of I P T) (LinkIdx.of P (LinkCtx.of I P T).ents)
      (sigIdx P (LinkCtx.of I P T).S) g r = linkChksTSRI I P T g r := by
  have hF : (LinkCtx.of I P T).F = P.func? := by
    simp only [LinkCtx.of, funcMap_fun]
  have hS : (LinkCtx.of I P T).S = fun n => I.syms.lookup n := by
    simp only [LinkCtx.of, assocMap_fun]
  have hi := indFastCI_eq P (LinkCtx.of I P T).ents (LinkCtx.of I P T).S g
  simp only [linkChksWithTSXRI, linkChksTSRI, linkChksWithTSXR_of, linkChksTSR, hF,
    List.set_cons_zero, List.set_cons_succ, List.cons_append, List.nil_append]
  rw [hi, hS]
  rfl

end E2E.LinkCheck
