import FV.Link.DeadCleanupCompileTFastDefs
import FV.Link.DeadCleanupImage
import FV.E2E.LinkScopeFast
import FV.E2E.CalleeWith
import FV.E2E.LinkOutCleanupT

/-! # The typed scope's checks at the size of std (S11e6, #419)

`InScopePT` and `OutOkTCleanup` (the checks of `Link.DeadCleanup.compileExeT`'s typed branch) as
defined scan the program and the CLIF image's symbols at every function (`InScopePT`'s
`progScopeB`; `OutOkTCleanup`'s `calleeB`, `blrOk`, `P.func?`, `List.lookup`) and run the
pipeline sequentially (`OutOkTCleanup S.inputCleanup` compiles every function twice): hours of
`lean-link` on std's 28k functions. As `FV/E2E/LinkScopeFast.lean` (T3d) does for the integer
scope, the forms here evaluate the same conditions with hash maps, compute a function's own facts
once, compile the functions once in parallel tasks and check them in parallel, and are equal to
the definitions:

* `inScopePTPar_eq : inScopePTPar I = InScopePT I`;
* `calleeWithB_eq` (`FV/E2E/CalleeWith.lean`): the callers' declared names as a hash set
  (`calleeB`; `calleeSet` of `FV/E2E/LinkCheckFast.lean`);
* `outChksTWith_eq`: `outChksT` with the program's functions, the symbols and the callee set
  given;
* `outOkTFast_eq : outOkTFast S = OutOkTCleanup S.inputCleanup`.

No statement changes; generated code is unchanged (the checks only accept or reject).
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Backend.Proof.Driver

theorem inScopePTPar_eq (I : LinkInput) : inScopePTPar I = InScopePT I := by
  simp only [inScopePTPar, assocMap_fun, progScopeFastB_eq, InScopePT, Link.parMap_eq,
    List.all_map, Function.comp_def, id]

theorem siteOkWith_func? (P : Clif.Program) (g : Clif.Function) (may : Clif.Function → Bool)
    (vc : VCode) : siteOkWith P.func? P g may vc = siteOk P g may vc := rfl

theorem outChksTWith_eq (I : LinkInput) (P : Clif.Program) (g : Clif.Function)
    (r : Except String Art) :
    outChksTWith P.func? (fun n => I.syms.lookup n) (fun n => (calleeSet P).contains n)
      (P.funcs.any (!indFreeB ·)) P g r = outChksT I P g r := by
  simp only [outChksTWith, outChksT, indToWithB_declSet, siteOkWith_func?, calleeWithB_eq,
    calleeIntChk]

theorem outOkTRFast_eq (I : LinkInput) (R : Res) : outOkTRFast I R = outOkTR I R := by
  simp only [outOkTRFast, outOkTR, funcMap_fun, assocMap_fun, outChksTWith_eq, Link.parMap_eq,
    List.all_map, Function.comp_def, id]

end E2E.LinkCheck

namespace Link.DeadCleanup

open E2E E2E.LinkCheck

theorem outOkTFast_eq (S : LinkSpec) : outOkTFast S = OutOkTCleanup S.inputCleanup := by
  simp only [outOkTFast, outOkTRFast_eq, parResultsCleanupT_eq, OutOkTCleanup]
  rfl

end Link.DeadCleanup
