import FV.E2E.LinkSiteTCRIDefs
import FV.E2E.SemanticPipelineCheckTRDefs

/-! # The typed checks over the externs a function invokes: the definitions the executables run

`staticChksWithTSRI`, `chksWithTSRI`, `okRWithTSRI`, its std-sized form `okRWithTSRIFast` and the
`@[csimp]` equation `okRWithTSRI_eq_fast`, kept with the definitions so that every importer
compiles `okRWithTSRI` to the fast form. The module doc and the theorems are in
`FV/E2E/SemanticPipelineCheckTRI.lean`.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

set_option autoImplicit false

/-- `staticChksWithTSR` with the indirect-call signatures checked as the typed scope asks
(`indSigsAbiOk`: `sigAbiOk`, `InSubsetTCF.indSigs`; stack-passed arguments allowed since S5). -/
def staticChksWithTSRI (stage : Clif.Function → VCode → VCode) (I : LinkInput) (g : Clif.Function)
    (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  [("compiled: pipeline", r.toBool),
   ("compiled: Stock (SemanticNI without call sites, or lowerCheck) or lowerFunction lowerCheckT/TCF",
     lowerOkTSRB g a.vc a.vcp),
   ("compiled: prepCheck", prepCheck (stage g a.vc) a.vcp),
   ("compiled: checkAlloc", (checkAlloc a.vcp a.rf).toBool),
   ("covered", formsCoveredB ⟨a.fa.k, a.af.slotBase⟩ a.vcp),
   ("sretRets", allInsts a.vc (retsB g)),
   ("argRegs: distinct", decide (regLocs g.sig).Nodup),
   ("argRegs: argument registers", (regLocs g.sig).all (·.isArgReg)),
   ("argRegs: width ≤ 64", g.sig.params.all (fun p => decide (p.ty.width ≤ 64))),
   ("entryRegs", entryB g a.vcp),
   ("fits", decide (a.base.toNat + 4 * a.fb.words.size ≤ 2 ^ 64)),
   ("depth", decide (frameDrop a.af ≤ I.D)),
   ("free (no return_call)", linkFreeB g),
   ("subset: storeTyped", Compile.storeTypedB g),
   ("subset: ABI signatures", sigAbiOk g.sig && g.externs.all (fun e => sigAbiOk e.2.sig)),
   ("subset: indirect-call signatures", indSigsAbiOk g),
   ("sret: subset E, lowerCheck, or returns in retX", !(g.sig.params.any (·.purpose == .sret)) ||
     (Compile.functionE g && lowerCheck g a.vc) || allInsts a.vc (retsXB g.sig.returns.length))]

/-- The per-function checks of `okRWithTSRI`: `staticChksWithTSRI` and the link checks over the
invoked externs (`linkChksTSRI`). -/
def chksWithTSRI (stage : Clif.Function → VCode → VCode) (I : LinkInput) (P : Clif.Program)
    (T : List (Clif.Function × Art)) (g : Clif.Function) (r : Except String Art) :
    List (String × Bool) :=
  staticChksWithTSRI stage I g r ++ linkChksTSRI I P T g r

/-- **The typed checks on any pipeline's results with the register-guarded calls, over the
externs a function invokes** (#1086): `okRWithTSR` with `linkChksTSRI` (`outFits` for the externs
a function calls directly, or all when it has an indirect call; `indSig` with stack-passed
parameters at the call sites' locations; `indOutFits`) and `indSigsAbiOk`. -/
def okRWithTSRI (stage : Clif.Function → VCode → VCode) (I : LinkInput) (R : Res) : Bool :=
  (globalChks I (progOf R) (tabOf R)).all (·.2) &&
    R.all fun e => (chksWithTSRI stage I (progOf R) (tabOf R) e.1 e.2).all (·.2)

/-- `okRWithTSRI` with the lookups computed once (`LinkCtx.of`), the per-function checks in
parallel tasks (`Link.parMap`) and the program's scans indexed (`linkChksWithTSXRI_of`). The
compiler evaluates this in place of `okRWithTSRI` (`okRWithTSRI_eq_fast`, `@[csimp]`). -/
def okRWithTSRIFast (stage : Clif.Function → VCode → VCode) (I : LinkInput) (R : Res) : Bool :=
  let P := progOf R
  let T := tabOf R
  let C := LinkCtx.of I P T
  let X := LinkIdx.of P C.ents
  let SI := sigIdx P C.S
  (globalChksWith C I P T).all (·.2) &&
    (Link.parMap (fun e => (staticChksWithTSRI stage I e.1 e.2 ++ linkChksWithTSXRI C X SI e.1 e.2).all
      (·.2)) R).all id

@[csimp] theorem okRWithTSRI_eq_fast : @okRWithTSRI = @okRWithTSRIFast := by
  funext stage I R
  simp only [okRWithTSRIFast, okRWithTSRI, chksWithTSRI, assocMap_fun, globalChksWith_of,
    linkChksWithTSXRI_of, Link.parMap_eq, List.all_map, Function.comp_def, id]

end E2E.LinkCheck
