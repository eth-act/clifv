import FV.Backend.Proof.StockD0Code
import FV.Backend.Proof.DriverCheckCF
import FV.Backend.SemanticNICheck
import FV.E2E.LinkCheck

/-! # The typed checks with the Stock validator: the definitions the executables run

`lowersToB`, `lowerOkTSB`, `retsXB` and `staticChksWithTS`. The theorems are in
`FV/E2E/SemanticPipelineCheckT.lean`. Kept free of proofs.
-/

namespace E2E.LinkCheck
open Backend Backend.Proof Backend.Proof.Driver

/-- `lowerFunction g = .ok vc`, decided. -/
def lowersToB (g : Clif.Function) (vc : VCode) : Bool :=
  match lowerFunction g with
  | .ok v => decide (v = vc)
  | .error _ => false

/-- The lowering check of `okRWithTS`: the Stock validator on an integer function without `sret`
parameter, or the typed validators on `lowerFunction`'s output. -/
def lowerOkTSB (g : Clif.Function) (vc : VCode) : Bool :=
  (Compile.functionE g && !(g.sig.params.any (·.purpose == .sret)) && SemanticNI.check g vc) ||
    (lowersToB g vc &&
      ((Compile.functionET g && lowerCheckT g vc) || (Compile.functionETCF g && lowerCheckTCF g vc)))

/-- Every return of the code is in its `retX` register (`RetsX k`, decided per instruction). -/
def retsXB (k : Nat) : MInst → Bool
  | .rets us => decide (us.map (·.2) = (List.range us.length).map (retX k))
  | _ => true

def staticChksWithTS (stage : Clif.Function → VCode → VCode) (I : LinkInput) (g : Clif.Function)
    (r : Except String Art) : List (String × Bool) :=
  let a := getOk r
  [("compiled: pipeline", r.toBool),
   ("compiled: Stock SemanticNI or lowerFunction lowerCheckT/TCF", lowerOkTSB g a.vc),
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
