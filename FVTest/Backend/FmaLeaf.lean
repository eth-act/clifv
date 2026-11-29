import FV.E2E.FmaLeafFinal
import FV.E2E.DeadCleanupFinal
import FV.Backend.LinearScan

/-!
Four scalar `isa/aarch64/fma.clif` leaves: the actual ISLE run fires the appropriate rule 3,
the dead `fneg`s are absent from validated preparation's input, and the frameless emitter
writes the fused instruction followed by `ret`. These are executable regressions, not proof
premises of the leaf simulation.
-/

namespace E2E.FmaLeaf

open Backend Backend.Proof Isle.Aarch64

private def fixture (w : Width) (both : Bool) : Clif.Function where
  name := "fma_leaf"
  sig := { params := List.replicate 3 { ty := w.ty }, returns := [{ ty := w.ty }] }
  blocks := [block w both]

private def checkFixture (w : Width) (both : Bool) (word : BitVec 32) : Except String Bool := do
  let f := fixture w both
  let (ctx, _, st) ← buildCtx f
  let raw ← lowerFunction f
  let code := cleanupStageChecked true f raw
  let some vb := code.blocks[0]? | return false
  let some (MInst.rets [(Reg.vreg d .float, Reg.v 0)]) := vb.insts[2]? | return false
  let i := foldedInst ctx d w both
  let st := { st with nextVreg := d }
  let (some (.regsVec _), st', fired) ← runTerm ctx "lower" [.inst (if both then 2 else 1)] st
    | return false
  if vb.insts != #[.args argRegs, i, .rets (retRegs d)] ||
      !fired.contains (helperRule both).id || st'.emitted != st.emitted.push i then
    return false
  let vcp ← prepareChecked code
  let rf ← leanAlloc vcp
  checkAlloc vcp rf
  let af ← lowerRFunc vcp rf
  let af := frameless false vcp af
  let fa ← emitFunc 0 af
  let some artifact := checkArtifact f vcp rf false fa | return false
  let fb := artifact.fb
  let some prepared := vcp.blocks[0]? | return false
  let badInsts := prepared.insts.set! 2 (.rets [(Reg.vreg d .float, Reg.v 1)])
  let badReturn := { vcp with blocks := #[{ prepared with insts := badInsts }] }
  return (checkArtifact { f with name := "unrelated_name" } vcp rf false fa).isSome &&
    (checkArtifact (fixture w (!both)) vcp rf false fa).isNone &&
    (checkArtifact f badReturn rf false fa).isNone &&
    (checkArtifact f vcp rf false { fa with size := fa.size + 4 }).isNone &&
    fb.words == #[word, 0xd65f03c0] && fb.relocs.isEmpty && fb.traps.isEmpty

#guard (checkFixture .f32 false 0x1f018800).toOption == some true
#guard (checkFixture .f64 false 0x1f418800).toOption == some true
#guard (checkFixture .f32 true 0x1f210800).toOption == some true
#guard (checkFixture .f64 true 0x1f610800).toOption == some true

end E2E.FmaLeaf
