import FV.E2E.LinkCheckTDefs

/-! # The typed checker on the compiler's own output: the definitions the executables run

`outChksT` and `outOkTR`. `OutOkT` and the theorems are in `FV/E2E/LinkOutT.lean`. Kept free of
proofs.
-/

namespace E2E.LinkCheck

open Backend Backend.Proof Backend.Proof.Driver

/-- **The output checks of the typed link** for the function `g` (pipeline result `r`) of the
program `P`. -/
def outChksT (I : LinkInput) (P : Clif.Program) (g : Clif.Function) (r : Except String Art) :
    List (String × Bool) :=
  let a := getOk r
  let fr := RAFrame.compute a.vcp a.rf
  let may := indToB (fun n => I.syms.lookup n) g
  [("compiled: checkAlloc", (checkAlloc a.vcp a.rf).toBool),
   ("covered", formsCoveredB ⟨a.fa.k, a.af.slotBase⟩ a.vcp),
   ("sretRets", allInsts a.vc (retsB g)),
   ("entryRegs", entryB g a.vcp),
   ("outFits", g.externs.all (fun e => !(P.func? e.2.name).isSome || outFitsB e.2.sig fr.intBase)),
   ("callRegs/blrRegs", allInsts a.vcp (siteB (siteOk P g may a.vcp))),
   ("sret: subset E", !(g.sig.params.any (·.purpose == .sret)) || Compile.functionE g),
   ("calleeInt", calleeIntChk I P g)]

/-- `outChksT` of every function of the results `R`. -/
def outOkTR (I : LinkInput) (R : Res) : Bool :=
  R.all fun e => (outChksT I (progOf R) e.1 e.2).all (·.2)

end E2E.LinkCheck
