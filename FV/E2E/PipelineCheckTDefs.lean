import FV.Backend.Proof.DriverCheckCF
import FV.E2E.LinkCheckTDefs
import FV.E2E.LinkSiteTC

/-! # Typed copies of `FV.E2E.PipelineCheck`: the definitions the executables run

`staticChksWithT`, `chksWithT` and `okRWithT`. The facts and theorems are in
`FV/E2E/PipelineCheckT.lean`. Kept free of proofs.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

def staticChksWithT (stage : Clif.Function → VCode → VCode) (I : LinkInput) (g : Clif.Function) (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  [("compiled: pipeline", r.toBool),
  ("compiled: lowerCheckT/TCF",
    (Compile.functionET g && lowerCheckT g a.vc) || (Compile.functionETCF g && lowerCheckTCF g a.vc)),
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
   ("subset: indirect-call signatures", indSigsOk g),
   ("sret: subset E, lowerCheck", !(g.sig.params.any (·.purpose == .sret)) ||
     (Compile.functionE g && lowerCheck g a.vc))]

def chksWithT (stage : Clif.Function → VCode → VCode) (I : LinkInput) (P : Clif.Program)
    (T : List (Clif.Function × Art)) (g : Clif.Function) (r : Except String Art) :
    List (String × Bool) := staticChksWithT stage I g r ++ linkChksT I P T g r ++ [("calleeInt", calleeIntChk I P g)]

def okRWithT (stage : Clif.Function → VCode → VCode) (I : LinkInput) (R : Res) : Bool :=
  (globalChks I (progOf R) (tabOf R)).all (·.2) &&
    R.all fun e => (chksWithT stage I (progOf R) (tabOf R) e.1 e.2).all (·.2)

end E2E.LinkCheck
