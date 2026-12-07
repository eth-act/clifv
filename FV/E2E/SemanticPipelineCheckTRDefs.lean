import FV.E2E.LinkSiteTCR
import FV.E2E.SemanticPipelineCheckTDefs

/-! # The typed checks with the register-guarded calls: the definitions the executables run

`lowerOkTSRB` and `staticChksWithTSR`. The module doc and the theorems are in
`FV/E2E/SemanticPipelineCheckTR.lean`. Kept free of proofs.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

set_option autoImplicit false

/-- **The lowering check of `okRWithTSR`**: `lowerOkTSB` whose Stock case admits a Stock-category
artifact (`SemanticNI.check`'s classifiers) only when the prepared code has no call site
(`noCallSitesB`), and otherwise the retained production artifact (`lowerCheck`): every function
with a call site takes the latter (#753 issuecomment-7229737530). -/
def lowerOkTSRB (g : Clif.Function) (vc vcp : VCode) : Bool :=
  (Compile.functionE g && !(g.sig.params.any (·.purpose == .sret)) &&
      ((noCallSitesB vcp && SemanticNI.check g vc) || lowerCheck g vc)) ||
    (lowersToB g vc &&
      ((Compile.functionET g && lowerCheckT g vc) || (Compile.functionETCF g && lowerCheckTCF g vc)))

def staticChksWithTSR (stage : Clif.Function → VCode → VCode) (I : LinkInput) (g : Clif.Function)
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
   ("subset: indirect-call signatures", indSigsOk g),
   ("sret: subset E, lowerCheck, or returns in retX", !(g.sig.params.any (·.purpose == .sret)) ||
     (Compile.functionE g && lowerCheck g a.vc) || allInsts a.vc (retsXB g.sig.returns.length))]

end E2E.LinkCheck
