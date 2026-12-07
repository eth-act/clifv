import FV.E2E.LinkCheck

/-! # The typed link checker: the definitions the executables run

`calleeIntChk`. The checker and its theorems are in `FV/E2E/LinkCheckT.lean`. Kept free of
proofs.
-/

namespace E2E.LinkCheck

/-- A function of `P` that `P` may call returns integers. -/
def calleeIntChk (I : LinkInput) (P : Clif.Program) (g : Clif.Function) : Bool :=
  !calleeB P (fun n => I.syms.lookup n) g || g.sig.returns.all (·.ty.isInt)

end E2E.LinkCheck
