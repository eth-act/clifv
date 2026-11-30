import FV.Link.SemanticExeWith
import FV.E2E.SemanticExecTS
import FV.E2E.SemanticExecTSR
import FV.E2E.SemanticExecTSRI

/-! # The typed executable compiler on a Stock route (#722)

`Link.SemanticCompilerWith.attemptT lower S file0`: the Stock route's pipeline and link
(`leanLinkProductionWith lower S file0 true`: per function the Stock lowering `lower`, falling
back to `lowerFunction` where it fails, then the dead cleanup; Cranelift's code where the Stock
lowerings are proven), accepted when the typed checks `okRWithTSRI` hold on its results: per
function the Stock validator `SemanticNI.check` on an integer function without `sret` parameter
and without call sites, the retained production check `lowerCheck`, or the typed validators
(`lowerCheckT`/`lowerCheckTCF`) on `lowerFunction`'s output, which admit the proven float
operations; a `blr` call site is checked for its shape, its registers being the entered
function's by the register guard of the world theorems (#753, `okRWithTSR`; it was `okRWithTS`,
which checked them per function it may enter); the stack-passed arguments of the externs a
function invokes fit its outgoing area, including through an indirect call (#1086,
`okRWithTSRI`; `okRWithTSR` asked it of every declared extern and allowed no stack-passed
argument at an indirect call). So float functions are verified inside the same
region as the Stock-lowered integer functions, with the code the Stock route emits (no
generated-code change).

Correctness: `attemptT_correct` (no call cycle reachable), `attemptT_correct_depth` (any
program, the stack of the depth-`M` budget), `attemptT_correct_peak` (the stack of the run's
peak call depth), each returned value in the ABI return register of its class
(`ExecBytes.ExecRefinesT`; integer returns in x0.., `ExecRefinesT.toExecRefines`). -/

set_option autoImplicit false
namespace Link.SemanticCompilerWith
open E2E E2E.LinkCheck E2E.BinCheck E2E.Elf E2E.SemanticBinary E2E.SemanticExecBytes Backend
variable {lower : ProductionLowering}

/-- The error of `attemptT` when its typed checks fail. -/
def outOkTSMsg : String :=
  "the typed checks on the Stock route's results fail (okRWithTSRI)"

/-- **The typed executable compiler on the Stock route `lower`** (#722): the dead-cleanup Stock
pipeline's results, accepted when the typed checks `okRWithTSRI` hold, linked by
`leanLinkProductionWith`. -/
def attemptT (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) :
    Except String ByteArray :=
  let I := S.inputProductionWith lower true
  if okRWithTSRI (productionStage true) I (I.resultsProductionWith lower true) then
    leanLinkProductionWith lower S file0 true
  else .error outOkTSMsg

/-- `attemptT` with the Stock route's pipeline run once (`attemptT_eq_fast`, `@[csimp]`): the
results the typed checks accept are the results the writer writes (`inputProductionWith`'s
depth does not change them), so the pipeline is not run again for the depth and the writer. -/
def attemptTFast (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) :
    Except String ByteArray :=
  let R := S.input0.resultsProductionWith lower true
  if okRWithTSRI (productionStage true) (S.input0.withDepth R) R then
    leanLinkWithResults S file0 (fun _ => R)
  else .error outOkTSMsg

@[csimp] theorem attemptT_eq_fast : @attemptT = @attemptTFast := by
  funext lower S file0
  have hl : leanLinkProductionWith lower S file0 true =
      leanLinkWithResults S file0 (fun _ => S.input0.resultsProductionWith lower true) :=
    leanLinkWithResults_congr S file0 (parResultsProductionWith_eq lower S.input0 true)
  have hr : (S.input0.withDepth (S.input0.resultsProductionWith lower true)).resultsProductionWith
      lower true = S.input0.resultsProductionWith lower true := rfl
  simp only [attemptT, attemptTFast, LinkSpec.inputProductionWith, hl, hr]

/-- `attemptT`'s output passed the typed checks over the invoked externs (`okBTSRI`; #1086: it
was `okBTSR`, false of `attemptT`'s output where a function takes the address of a function with
stack-passed parameters without calling it, `FVTest/Link/OutFitsR1Witness.lean`; #753: before
that `okBTS`). -/
theorem attemptT_spec {S : LinkSpec} {file0 file : ByteArray}
    (h : attemptT lower S file0 = .ok file) :
    SemanticStackBound.okBTSRI (input lower S true) = true ∧
    leanLinkProductionWith lower S file0 true = .ok file := by
  simp only [attemptT] at h
  split at h
  · rename_i checked
    exact ⟨checked, h⟩
  · cases h

/-- **The typed executable compiler on a Stock route is correct**: for `attemptT lower S file0 =
.ok file` and an outside call of a function `f` of the program (no call cycle reachable from it),
the executable machine run of `file`'s own words refines the whole-program CLIF run, each returned
value in the ABI return register of its class (`ExecRefinesT`). -/
theorem attemptT_correct {S : LinkSpec} {file0 file : ByteArray}
    (h : attemptT lower S file0 = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S true) B))
    (hH : HooksSim (input lower S true) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S true)).func? n = some f)
    (hc : ¬ SemanticStackBound.CycleFrom
      (SemanticStackBound.Calls (input lower S true) (input lower S true).results) f) (M : Nat)
    {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State} (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S true) (BinCheck.roByte (input lower S true) S.data) f
      (SemanticStackBound.stackFn (input lower S true) f) r args cs.mem)
    (hr : ClifRun (input lower S true) B f r args cs)
    (htr : TrapsExplicit (Clif.linkEnvN (prog (input lower S true)) B.env M)
      (prog (input lower S true)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S true) f).fb (art (input lower S true) f).base
      (xreg 30 r) (step (input lower S true) B file) r
      (RelocAtWithResults (input lower S true) (input lower S true).results)
      (Clif.runLoop B.env (prog (input lower S true)) (M + 1) cs) := by
  obtain ⟨hin, hl⟩ := attemptT_spec h
  exact binary_correct_exec_provenTSRI hin
    (codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (gotOk_leanLink hl) B hB hH hf hc
    M hX ho (outsideAvoids_leanLink hl _ _ _ _ _) hr htr

/-- **The typed executable compiler on a Stock route is correct for recursive programs**:
`attemptT_correct` without the call-graph premise, the outside caller providing
`frameDrop + (D * M + pbMax)` bytes of stack (statement change for #581: the unrolled stack
probes of the deepest frame touch up to `pbMax` bytes below the frames). -/
theorem attemptT_correct_depth {S : LinkSpec} {file0 file : ByteArray}
    (h : attemptT lower S file0 = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S true) B))
    (hH : HooksSim (input lower S true) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S true)).func? n = some f)
    (M : Nat) {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S true) (BinCheck.roByte (input lower S true) S.data) f
      (frameDrop (art (input lower S true) f).af +
        ((input lower S true).D * M + pbMax (input lower S true))) r args cs.mem)
    (hr : ClifRun (input lower S true) B f r args cs)
    (htr : TrapsExplicit (Clif.linkEnvN (prog (input lower S true)) B.env M)
      (prog (input lower S true)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S true) f).fb (art (input lower S true) f).base
      (xreg 30 r) (step (input lower S true) B file) r
      (RelocAtWithResults (input lower S true) (input lower S true).results)
      (Clif.runLoop B.env (prog (input lower S true)) (M + 1) cs) := by
  obtain ⟨hin, hl⟩ := attemptT_spec h
  exact binary_correct_exec_depth_provenTSRI hin
    (codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (gotOk_leanLink hl) B hB hH hf M hX
    ho (outsideAvoids_leanLink hl _ _ _ _ _) hr htr

/-- **The typed executable compiler on a Stock route is correct for recursive programs, with the
stack of the run's peak call depth** (L1d): `attemptT_correct_depth` with
`frameDrop + (D * d + pbMax)` bytes of stack, `d` bounding the whole-program CLIF run's call depth
(`Clif.DepthLe`). -/
theorem attemptT_correct_peak {S : LinkSpec} {file0 file : ByteArray}
    (h : attemptT lower S file0 = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S true) B))
    (hH : HooksSim (input lower S true) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S true)).func? n = some f)
    (F d : Nat) {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S true) (BinCheck.roByte (input lower S true) S.data) f
      (frameDrop (art (input lower S true) f).af +
        ((input lower S true).D * d + pbMax (input lower S true))) r args cs.mem)
    (hr : ClifRun (input lower S true) B f r args cs)
    (hd : Clif.DepthLe B.env (prog (input lower S true)) d cs)
    (htr : TrapsExplicit (Clif.linkEnvD (prog (input lower S true)) B.env F d)
      (prog (input lower S true)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S true) f).fb (art (input lower S true) f).base
      (xreg 30 r) (step (input lower S true) B file) r
      (RelocAtWithResults (input lower S true) (input lower S true).results)
      (Clif.runLoop B.env (prog (input lower S true)) (F + 1) cs) := by
  obtain ⟨hin, hl⟩ := attemptT_spec h
  exact binary_correct_exec_peak_provenTSRI hin
    (codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (gotOk_leanLink hl) B hB hH hf F d
    hX ho (outsideAvoids_leanLink hl _ _ _ _ _) hr hd htr

end Link.SemanticCompilerWith
