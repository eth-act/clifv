import FV.E2E.CalleeWith
import FV.E2E.LinkScopeDefsT
import FV.E2E.LinkScopeFast
import FV.Link.DeadCleanupImage

/-! # The typed scope's checks at the size of std: the definitions the executables run

`inScopePTPar`, `siteOkWith`, `outChksTWith`, `outOkTRFast` and `outOkTFast`. The module doc
and the equations with the specifications are in `FV/Link/DeadCleanupCompileTFast.lean`. Kept
free of proofs.
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Backend.Proof.Driver

/-- `InScopePT` with the per-function conditions (`fnScopeTB`) evaluated in parallel tasks, the
program-level ones with hash maps (`progScopeFastB`). -/
def inScopePTPar (I : LinkInput) : Bool :=
  let sy := assocMap I.syms
  progScopeFastB I.prog (fun n => sy[n]?) && (Link.parMap fnScopeTB I.prog.funcs).all id

/-- `siteOk` with the program's functions looked up through `F`. -/
def siteOkWith (F : String → Option Clif.Function) (P : Clif.Program) (g : Clif.Function)
    (may : Clif.Function → Bool) (vc : VCode) (info : CallInfo) : Bool :=
  match info.dest with
  | .sym n => match F n with
    | some h => g.externs.any (fun e => e.2.name == n) &&
        decide (info.uses = retPairs (decU info.uses)) &&
        decide (info.defs = callDefs (decD info.defs)) &&
        decide ((decU info.uses).map (·.2) = regLocs h.sig) &&
        decide (((decD info.defs).map (·.1)).take (sigRets h.sig).length =
          (List.range (min (sigRets h.sig).length (decD info.defs).length)).map Reg.x)
    | none => true
  | .reg _ => blrOk P may (gotOf vc) info

/-- **`outChksT` with the program's functions (`F`), the CLIF image's symbols (`S`), the declared
names (`cs`) and `anyInd` given**, and `g`'s facts for `indToB` computed once (`outChksTWith_eq`). -/
def outChksTWith (F : String → Option Clif.Function) (S : String → Option Nat)
    (cs : String → Bool) (anyInd : Bool) (P : Clif.Program) (g : Clif.Function)
    (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  let Ds := declSet g
  let may := indToWithB S (indFreeB g) (fun n => Ds.contains n) (indSigs g) g
  [("compiled: checkAlloc", (checkAlloc a.vcp a.rf).toBool),
   ("covered", formsCoveredB ⟨a.fa.k, a.af.slotBase⟩ a.vcp),
   ("sretRets", allInsts a.vc (retsB g)),
   ("entryRegs", entryB g a.vcp),
   ("outFits", g.externs.all (fun e => !(F e.2.name).isSome || outFitsB e.2.sig fr.intBase)),
   ("callRegs/blrRegs", allInsts a.vcp (siteB (siteOkWith F P g may a.vcp))),
   ("sret: subset E", !(g.sig.params.any (·.purpose == .sret)) || Compile.functionE g),
   ("calleeInt", !calleeWithB cs anyInd S g || g.sig.returns.all (·.ty.isInt))]

/-- `outOkTR I R` with the hash maps built once and the functions checked in parallel tasks. -/
def outOkTRFast (I : LinkInput) (R : Res) : Bool :=
  let P := progOf R
  let m := funcMap P
  let sy := assocMap I.syms
  let cs := calleeSet P
  let anyInd := P.funcs.any (!indFreeB ·)
  (Link.parMap (fun e => (outChksTWith (fun n => m[n]?) (fun n => sy[n]?) (fun n => cs.contains n)
    anyInd P e.1 e.2).all (·.2)) R).all id

end E2E.LinkCheck

namespace Link.DeadCleanup

open E2E E2E.LinkCheck

/-- **`OutOkTCleanup S.inputCleanup`, the pipeline run once in parallel**: the cleanup input is
`S.input0.withDepth S.input0.resultsCleanupT`, and the results do not read the depth
(`outOkTFast_eq`). -/
def outOkTFast (S : LinkSpec) : Bool :=
  let I0 := S.input0
  let Rs := parResultsCleanupT I0
  outOkTRFast (I0.withDepth Rs) Rs

end Link.DeadCleanup
