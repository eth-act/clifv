import FV.Link.SemanticCompileT

/-! Class-aware typed executable compilation for both production stages. -/

set_option autoImplicit false
namespace Link.TypedCompilerWith
open E2E E2E.LinkCheck E2E.BinCheck E2E.Elf E2E.SemanticBinary E2E.SemanticExecBytes Backend
open Link.SemanticCompilerWith
variable {lower : ProductionLowering}

/-- The error of `attempt` when its typed checks fail. -/
def outOkTSMsg : String :=
  "the typed checks on the Stock route's results fail (okRWithTSRI)"

/-- Keep either the raw or cleanup production stage under the class-aware typed checks with the
register-guarded calls over the invoked externs (`okRWithTSRI`, #1086; `okRWithTSR`, #753). -/
def attempt (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) (cleanup : Bool) :
    Except String ByteArray :=
  let I := S.inputProductionWith lower cleanup
  if okRWithTSRI (productionStage cleanup) I (I.resultsProductionWith lower cleanup) then
    leanLinkProductionWith lower S file0 cleanup
  else .error outOkTSMsg

/-- `attempt` with the Stock route's pipeline run once (`attempt_eq_fast`, `@[csimp]`; as
`SemanticCompilerWith.attemptTFast`). -/
def attemptFast (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) (cleanup : Bool) :
    Except String ByteArray :=
  let R := S.input0.resultsProductionWith lower cleanup
  if okRWithTSRI (productionStage cleanup) (S.input0.withDepth R) R then
    leanLinkWithResults S file0 (fun _ => R)
  else .error outOkTSMsg

@[csimp] theorem attempt_eq_fast : @attempt = @attemptFast := by
  funext lower S file0 cleanup
  have hl : leanLinkProductionWith lower S file0 cleanup =
      leanLinkWithResults S file0 (fun _ => S.input0.resultsProductionWith lower cleanup) :=
    leanLinkWithResults_congr S file0 (parResultsProductionWith_eq lower S.input0 cleanup)
  have hr : (S.input0.withDepth (S.input0.resultsProductionWith lower cleanup)).resultsProductionWith
      lower cleanup = S.input0.resultsProductionWith lower cleanup := rfl
  simp only [attempt, attemptFast, LinkSpec.inputProductionWith, hl, hr]

/-- `attempt`'s output passed the typed checks over the invoked externs (`okBTSRI`; #1086: it was
`okBTSR`, false of `attempt … true`'s output where a function takes the address of a function
with stack-passed parameters without calling it, `FVTest/Link/OutFitsR1Witness.lean`; #753:
before that `okBTS`). -/
theorem attempt_spec {S : LinkSpec} {cleanup : Bool} {file0 file : ByteArray}
    (h : attempt lower S file0 cleanup = .ok file) :
    SemanticStackBound.okBTSRI (input lower S cleanup) = true ∧
    leanLinkProductionWith lower S file0 cleanup = .ok file := by
  simp only [attempt] at h
  split at h
  · rename_i checked
    exact ⟨checked, h⟩
  · cases h

/-- **The typed executable compiler on a Stock route is correct**: for `attempt lower S file0 cleanup =
.ok file` and an outside call of a function `f` of the program (no call cycle reachable from it),
the executable machine run of `file`'s own words refines the whole-program CLIF run, each returned
value in the ABI return register of its class (`ExecRefinesT`). -/
theorem attempt_correct {S : LinkSpec} {cleanup : Bool} {file0 file : ByteArray}
    (h : attempt lower S file0 cleanup = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S cleanup) B))
    (hH : HooksSim (input lower S cleanup) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S cleanup)).func? n = some f)
    (hc : ¬ SemanticStackBound.CycleFrom
      (SemanticStackBound.Calls (input lower S cleanup) (input lower S cleanup).results) f) (M : Nat)
    {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State} (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S cleanup) (BinCheck.roByte (input lower S cleanup) S.data) f
      (SemanticStackBound.stackFn (input lower S cleanup) f) r args cs.mem)
    (hr : ClifRun (input lower S cleanup) B f r args cs)
    (htr : TrapsExplicit (Clif.linkEnvN (prog (input lower S cleanup)) B.env M)
      (prog (input lower S cleanup)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S cleanup) f).fb (art (input lower S cleanup) f).base
      (xreg 30 r) (step (input lower S cleanup) B file) r
      (RelocAtWithResults (input lower S cleanup) (input lower S cleanup).results)
      (Clif.runLoop B.env (prog (input lower S cleanup)) (M + 1) cs) := by
  obtain ⟨hin, hl⟩ := attempt_spec h
  exact binary_correct_exec_provenTSRI hin
    (SemanticCompilerWith.codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (SemanticCompilerWith.gotOk_leanLink hl) B hB hH hf hc
    M hX ho (SemanticCompilerWith.outsideAvoids_leanLink hl _ _ _ _ _) hr htr

/-- **The typed executable compiler on a Stock route is correct for recursive programs**:
`attempt_correct` without the call-graph premise, the outside caller providing
`frameDrop + (D * M + pbMax)` bytes of stack (#581: `pbMax`, the most bytes a function's stack
probes write below its frame). -/
theorem attempt_correct_depth {S : LinkSpec} {cleanup : Bool} {file0 file : ByteArray}
    (h : attempt lower S file0 cleanup = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S cleanup) B))
    (hH : HooksSim (input lower S cleanup) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S cleanup)).func? n = some f)
    (M : Nat) {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S cleanup) (BinCheck.roByte (input lower S cleanup) S.data) f
      (frameDrop (art (input lower S cleanup) f).af +
        ((input lower S cleanup).D * M + pbMax (input lower S cleanup))) r args cs.mem)
    (hr : ClifRun (input lower S cleanup) B f r args cs)
    (htr : TrapsExplicit (Clif.linkEnvN (prog (input lower S cleanup)) B.env M)
      (prog (input lower S cleanup)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S cleanup) f).fb (art (input lower S cleanup) f).base
      (xreg 30 r) (step (input lower S cleanup) B file) r
      (RelocAtWithResults (input lower S cleanup) (input lower S cleanup).results)
      (Clif.runLoop B.env (prog (input lower S cleanup)) (M + 1) cs) := by
  obtain ⟨hin, hl⟩ := attempt_spec h
  exact binary_correct_exec_depth_provenTSRI hin
    (SemanticCompilerWith.codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (SemanticCompilerWith.gotOk_leanLink hl) B hB hH hf M hX
    ho (SemanticCompilerWith.outsideAvoids_leanLink hl _ _ _ _ _) hr htr

/-- **The typed executable compiler on a Stock route is correct for recursive programs, with the
stack of the run's peak call depth** (L1d): `attempt_correct_depth` with
`frameDrop + (D * d + pbMax)` bytes of stack (#581), `d` bounding the whole-program CLIF run's call depth
(`Clif.DepthLe`). -/
theorem attempt_correct_peak {S : LinkSpec} {cleanup : Bool} {file0 file : ByteArray}
    (h : attempt lower S file0 cleanup = .ok file) (B : BaseEnv)
    (hB : BaseOk (sys (input lower S cleanup) B))
    (hH : HooksSim (input lower S cleanup) B) {n : String} {f : Clif.Function}
    (hf : (prog (input lower S cleanup)).func? n = some f)
    (F d : Nat) {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State}
    (hX : (imageOf file).Intact r)
    (ho : OutsideCall (input lower S cleanup) (BinCheck.roByte (input lower S cleanup) S.data) f
      (frameDrop (art (input lower S cleanup) f).af +
        ((input lower S cleanup).D * d + pbMax (input lower S cleanup))) r args cs.mem)
    (hr : ClifRun (input lower S cleanup) B f r args cs)
    (hd : Clif.DepthLe B.env (prog (input lower S cleanup)) d cs)
    (htr : TrapsExplicit (Clif.linkEnvD (prog (input lower S cleanup)) B.env F d)
      (prog (input lower S cleanup)).bare cs) :
    ExecBytes.ExecRefinesT (art (input lower S cleanup) f).fb (art (input lower S cleanup) f).base
      (xreg 30 r) (step (input lower S cleanup) B file) r
      (RelocAtWithResults (input lower S cleanup) (input lower S cleanup).results)
      (Clif.runLoop B.env (prog (input lower S cleanup)) (F + 1) cs) := by
  obtain ⟨hin, hl⟩ := attempt_spec h
  exact binary_correct_exec_peak_provenTSRI hin
    (SemanticCompilerWith.codeMap_leanLink hl) (ProductionImageWithProof.bin_ok hl) (SemanticCompilerWith.gotOk_leanLink hl) B hB hH hf F d
    hX ho (SemanticCompilerWith.outsideAvoids_leanLink hl _ _ _ _ _) hr hd htr

/-- The previous cleanup-only compiler retains its exact definition. -/
theorem attempt_cleanup_eq (lower : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) :
    attempt lower S file0 true = SemanticCompilerWith.attemptT lower S file0 := rfl

end Link.TypedCompilerWith
