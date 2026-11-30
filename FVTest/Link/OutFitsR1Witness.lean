import FV.Link.TypedStockShared
import FV.Link.TypedCompileModes
import FV.E2E.StockProductionFixtures
import FV.Backend.Lowering.StockArithmeticNI
import FVTest.Link.DeadCleanupWitness
import FV.E2E.TypedProductionChecksRI

/-! # Witnesses of #1086 (the typed checks over the externs a function invokes, `okRWithTSRI`)

**The fixture (blake3's `test_hash_many` shape, #1086):**
* `%hm` takes ten `i64` parameters: x0-x7 and two on the stack (blake3's `hash_many`).
* `%f(i64, i64)` calls its first argument with ten `i64` arguments (`call_indirect sig0`), two of
  them on the stack (blake3's `test_hash_many_fn`).
* `%g(i64)` takes `%hm`'s address (`func_addr`, a declaration it never calls) and passes it to
  `%f` (blake3's `test_hash_many#1`).

The checks before #1086 (`okRWithTSR`, `okBTSR`) fail on it:
* `%g`: `outFits`. Every declared function of the program had to have its stack-passed parameters
  inside `%g`'s outgoing area, `%hm` included; `%g` passes no stack argument, so its area is empty.
* `%f`: `indScope/indSig` (a function an indirect call may enter took register parameters only)
  and `subset: indirect-call signatures` (`indSigsOk`: at most 8 parameters).

`okRWithTSRI` asks `outFits` only for the externs a function calls directly, or for all of them
when it has an indirect call (`%g` has none and calls only `%f`); it admits a callee with
stack-passed parameters when every indirect-call signature with its parameter types puts them
where it expects them (equal `locsOf`; `%f`'s `sig0` and `%hm`), and asks the stack-passed
arguments of the indirect calls to fit the outgoing area (`indOutFits`). `attemptT` succeeds on
the fixture, and `attemptT_correct` applies to `%g` and `%f` (`correct_applies_g`,
`correct_applies_f`).

**The three changed texts are false in their old form:** `attemptT_spec_old_false`,
`attempt_spec_old_false`, `attemptTFrom_stockFails_old_false`.

**Negative witnesses:**
* `outFits` (`outFits_negative`, `outFits_direct_false`): `%g3` takes `%hm`'s address and makes an
  indirect call of one argument. With an indirect call every declared function counts, and `%hm`'s
  stack parameters do not fit `%g3`'s (empty) outgoing area: the typed route rejects the program and
  `stockFailsRI` names `%g3` with `outFits`. A direct call counts too: the check over a function
  calling `%hm` fails for an outgoing area smaller than `%hm`'s 16 stack bytes.
* `indSig` (`indSig_negative`): `%f2` declares `%hs(i64 sret, i64 × 9)` and makes an indirect call
  with ten `i64` parameters (`sig1`). The parameter types are the same, so the call may enter `%hs`
  (`DeclN`, `IndTyMatch`), but the locations differ (x8 for the `sret` pointer, one stack slot,
  against x0-x7 and two stack slots: `locs_differ`). The typed route rejects the program and
  `stockFailsRI` names `%f2` with `indScope/indSig`.

Decided by `native_decide` (witness only): `lake build FVTest.Link.OutFitsR1Witness`. -/

namespace E2E.OutFitsR1Witness
set_option autoImplicit false
open E2E E2E.LinkCheck Link Backend Backend.Proof Backend.Proof.Driver
open E2E.BinCheck E2E.Elf E2E.SemanticBinary E2E.SemanticExecBytes
open E2E.DeadCleanupExecutableWitness (placeholder)

def srcHM : String := "function %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
    v10 = iadd v0, v9
    return v10
}
"

/-- blake3's `test_hash_many_fn` shape: an indirect call with ten arguments, two on the stack. -/
def srcF : String := "function %f(i64, i64) -> i64 system_v {
    sig0 = (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64, v1: i64):
    v2 = call_indirect sig0, v0(v1, v1, v1, v1, v1, v1, v1, v1, v1, v1)
    return v2
}
"

/-- blake3's `test_hash_many#1` shape: `%hm`'s address passed to `%f`, `%hm` never called. -/
def srcG : String := "function %g(i64) -> i64 system_v {
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
    fn1 = %f(i64, i64) -> i64 system_v
block0(v0: i64):
    v1 = func_addr.i64 fn0
    v2 = call fn1(v1, v0)
    return v2
}
"

/-- The Stock route of the fixture. -/
def lower : ProductionLowering := Stock.Arithmetic.lowerValidated

/-- The fixture's functions `fs` placed by the Stock route, the functions `syms` with addresses (a
function of the program an indirect call may enter, `LinkCheck.mayB`). -/
def specOf (fs syms : List String) : LinkSpec :=
  ({ funcs := fs.map fun s => { clif := s, ra := "{}" },
     names := [], sizes := [], outside := [], symNames := syms, R := 0x1000000 } : LinkSpec).placedProductionWith
    lower true

def fileOf (S : LinkSpec) : ByteArray :=
  placeholder S.R S.size (S.addrs.map fun p => (BinCheck.symName p.1, p.2))

/-- The Stock route's placement of the fixture. -/
def spec : LinkSpec := specOf [srcHM, srcF, srcG] ["hm", "f", "g"]
def file0 : ByteArray := fileOf spec
def input : SemanticStackBound.CompilerInput := SemanticCompilerWith.input lower spec true
/-- The route's results (`attemptTFast`'s). -/
def res : Res := spec.input0.resultsProductionWith lower true

/-- `name` is listed by `fails` with the check `chk`. -/
def failsWith (fails : List (String × List String)) (name chk : String) : Bool :=
  fails.any fun e => e.1 == name && e.2.contains chk

def checks : Bool :=
  !SemanticStackBound.okBTSR input && SemanticStackBound.okBTSRI input &&
    failsWith (TypedStockShared.stockFailsR spec res) "g" "outFits" &&
    failsWith (TypedStockShared.stockFailsR spec res) "f" "indScope/indSig" &&
    failsWith (TypedStockShared.stockFailsR spec res) "f" "subset: indirect-call signatures" &&
    (TypedStockShared.stockFailsRI spec res).isEmpty &&
    (SemanticCompilerWith.attemptT lower spec file0).toBool &&
    (TypedStockShared.attemptTFrom spec file0 res).toBool

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checks_true : checks = true := by native_decide -- witness: native_decide

theorem parts : SemanticStackBound.okBTSR input = false ∧ SemanticStackBound.okBTSRI input = true ∧
    (TypedStockShared.stockFailsR spec res).isEmpty = false ∧
    (∃ file, SemanticCompilerWith.attemptT lower spec file0 = .ok file) ∧
    ∃ file, TypedStockShared.attemptTFrom spec file0 res = .ok file := by
  have h := checks_true
  simp only [checks, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb, hr⟩, hg⟩, -⟩, -⟩, -⟩, ha⟩, hf⟩ := h
  refine ⟨hb, hr, ?_, ?_, ?_⟩
  · cases e : (TypedStockShared.stockFailsR spec res) with
    | nil => rw [e] at hg; simp [failsWith] at hg
    | cons _ _ => rfl
  · cases e : SemanticCompilerWith.attemptT lower spec file0 with
    | error m => rw [e] at ha; cases ha
    | ok file => exact ⟨file, rfl⟩
  · cases e : TypedStockShared.attemptTFrom spec file0 res with
    | error m => rw [e] at hf; cases hf
    | ok file => exact ⟨file, rfl⟩

/-- **`attemptT_spec`'s text before #1086 is false**: `attemptT` succeeds where `okBTSR` fails. -/
theorem attemptT_spec_old_false : ¬ ∀ {lower : ProductionLowering} {S : LinkSpec}
    {file0 file : ByteArray}, SemanticCompilerWith.attemptT lower S file0 = .ok file →
      SemanticStackBound.okBTSR (SemanticCompilerWith.input lower S true) = true ∧
      leanLinkProductionWith lower S file0 true = .ok file := by
  intro hold
  obtain ⟨hb, -, -, ⟨file, hf⟩, -⟩ := parts
  have := (hold hf).1
  rw [show SemanticCompilerWith.input lower spec true = input from rfl, hb] at this
  cases this

/-- **`attempt_spec`'s text before #1086 is false** (`attempt … true` is `attemptT`). -/
theorem attempt_spec_old_false : ¬ ∀ {lower : ProductionLowering} {S : LinkSpec} {cleanup : Bool}
    {file0 file : ByteArray}, TypedCompilerWith.attempt lower S file0 cleanup = .ok file →
      SemanticStackBound.okBTSR (SemanticCompilerWith.input lower S cleanup) = true ∧
      leanLinkProductionWith lower S file0 cleanup = .ok file := by
  intro hold
  obtain ⟨hb, -, -, ⟨file, hf⟩, -⟩ := parts
  rw [← TypedCompilerWith.attempt_cleanup_eq] at hf
  have := (hold hf).1
  rw [show SemanticCompilerWith.input lower spec true = input from rfl, hb] at this
  cases this

/-- **`attemptTFrom_stockFails`'s text before #1086 is false**: `attemptTFrom` succeeds where the
failures of `okRWithTSR` (`stockFailsR`) are not empty. -/
theorem attemptTFrom_stockFails_old_false : ¬ ∀ (SP : LinkSpec) (file0 : ByteArray) (R : Res),
    TypedStockShared.attemptTFrom SP file0 R = if (TypedStockShared.stockFailsR SP R).isEmpty then
      leanLinkWithResults SP file0 (fun _ => R) else .error SemanticCompilerWith.outOkTSMsg := by
  intro hold
  obtain ⟨-, -, hs, -, ⟨file, hf⟩⟩ := parts
  have := hold spec file0 res
  rw [hf, hs] at this
  cases this

/-- The conclusion of `attemptT_correct` at the function `n` of the spec `S` on the Stock route
`lw` (`attemptT lw S file0` succeeds, and every outside call of `n` is refined by the
executable's run). -/
def AppliesAt (lw : ProductionLowering) (S : LinkSpec) (file0 : ByteArray) (n : String) : Prop :=
  let I := SemanticCompilerWith.input lw S true
  ∃ file g,
    SemanticCompilerWith.attemptT lw S file0 = .ok file ∧
    (prog I).func? n = some g ∧
    ∀ (B : BaseEnv), BaseOk (sys I B) → HooksSim I B →
    ¬ SemanticStackBound.CycleFrom (SemanticStackBound.Calls I I.results) g →
    ∀ (M : Nat) {r : Arm.ArmState} {args : List Clif.Val} {cs : Clif.State},
    (imageOf file).Intact r →
    OutsideCall I (BinCheck.roByte I S.data) g (SemanticStackBound.stackFn I g) r args cs.mem →
    ClifRun I B g r args cs →
    TrapsExplicit (Clif.linkEnvN (prog I) B.env M) (prog I).bare cs →
    ExecBytes.ExecRefinesT (art I g).fb (art I g).base (xreg 30 r) (step I B file) r
      (RelocAtWithResults I I.results) (Clif.runLoop B.env (prog I) (M + 1) cs)

/-- `attemptT_correct` instantiated at a function of the program. -/
theorem applies_at {lw : ProductionLowering} {S : LinkSpec} {file0 file : ByteArray} {n : String}
    (hf : SemanticCompilerWith.attemptT lw S file0 = .ok file)
    (hs : ((prog (SemanticCompilerWith.input lw S true)).func? n).isSome = true) :
    AppliesAt lw S file0 n := by
  obtain ⟨g, eg⟩ := Option.isSome_iff_exists.mp hs
  exact ⟨file, g, hf, eg, fun B hB hH hc M r args cs hX ho hr htr =>
    SemanticCompilerWith.attemptT_correct hf B hB hH eg hc M hX ho hr htr⟩

/-- **`attemptT_correct` applies to `%g`**, which takes the address of `%hm` (stack-passed
parameters) without calling it: every run of `%g`, through its call of `%f`, is refined by the
executable's. -/
theorem correct_applies_g : AppliesAt lower spec file0 "g" :=
  have ⟨_, hf⟩ := parts.2.2.2.1
  applies_at hf (by native_decide) -- witness: native_decide

/-- **`attemptT_correct` applies to `%f`**, whose indirect call passes two arguments on the stack
and may enter `%hm`. -/
theorem correct_applies_f : AppliesAt lower spec file0 "f" :=
  have ⟨_, hf⟩ := parts.2.2.2.1
  applies_at hf (by native_decide) -- witness: native_decide

/-- **The crate statement under `okRWithTSRI`** (`crate_correct_productionRI`) holds of `%g` of the
fixture, whose results `okRWithTSR` rejects (`parts`: `okBTSR input = false`). -/
theorem crate_correctRI_applies :
    TypedProductionChecks.CrateStmtProduction input.lower input.toLinkInput input.cleanup "g" :=
  TypedProductionChecks.crate_correct_productionRI (lower := input.lower) input.toLinkInput
    input.cleanup parts.2.1 _

/-! ## Negative witness: `outFits` -/

/-- `%hm`'s address and an indirect call of one argument: with an indirect call, every declared
function of the program counts for `outFits`. -/
def srcG3 : String := "function %g3(i64, i64) -> i64 system_v {
    sig0 = (i64) -> i64 system_v
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64, v1: i64):
    v2 = func_addr.i64 fn0
    v3 = call_indirect sig0, v1(v2)
    return v3
}
"

/-- A direct call of `%hm`. -/
def srcG4 : String := "function %g4(i64) -> i64 system_v {
    fn0 = %hm(i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) -> i64 system_v
block0(v0: i64):
    v1 = call fn0(v0, v0, v0, v0, v0, v0, v0, v0, v0, v0)
    return v1
}
"

def specOF : LinkSpec := specOf [srcHM, srcG3, srcG4] ["hm", "g3", "g4"]
def fileOF : ByteArray := fileOf specOF
def inputOF : SemanticStackBound.CompilerInput := SemanticCompilerWith.input lower specOF true
def resOF : Res := specOF.input0.resultsProductionWith lower true

/-- `outFitsIWithB` of the function `n` of the program `P` for an outgoing area of `ib` bytes. -/
def outFitsAt (P : Clif.Program) (n : String) (ib : Nat) : Bool :=
  match P.func? n with
  | some g => outFitsIWithB P.func? g ib
  | none => false

def checksOF : Bool :=
  !(SemanticCompilerWith.attemptT lower specOF fileOF).toBool &&
    failsWith (TypedStockShared.stockFailsRI specOF resOF) "g3" "outFits" &&
    !failsWith (TypedStockShared.stockFailsRI specOF resOF) "g4" "outFits" &&
    !outFitsAt (prog inputOF) "g4" 15 && outFitsAt (prog inputOF) "g4" 16 &&
    outFitsAt (prog input) "g" 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checksOF_true : checksOF = true := by native_decide -- witness: native_decide

/-- **`outFits` rejects a function with an indirect call whose declared callee's stack parameters
do not fit its outgoing area**: the typed route fails (`attemptT` errs) and its failures
(`stockFailsRI`, what lean-link leaves out) name `%g3` with `outFits`. `%g4`, which calls `%hm`
directly, passes (its outgoing area holds the call's 16 stack bytes). -/
theorem outFits_negative : (∃ m, SemanticCompilerWith.attemptT lower specOF fileOF = .error m) ∧
    ∃ e ∈ TypedStockShared.stockFailsRI specOF resOF, e.1 = "g3" ∧ "outFits" ∈ e.2 := by
  have h := checksOF_true
  simp only [checksOF, failsWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨ha, e, he, hn, hd⟩, -⟩, -⟩, -⟩, -⟩ := h
  refine ⟨?_, e, he, hn, hd⟩
  cases r : SemanticCompilerWith.attemptT lower specOF fileOF with
  | error m => exact ⟨m, rfl⟩
  | ok f => rw [r] at ha; cases ha

/-- **A direct call counts for `outFits`**: the check over `%g4` (a direct call of `%hm`, 16 stack
bytes) fails for an outgoing area of 15 bytes and holds for 16; the check over `%g` (no direct
call of `%hm`, no indirect call) holds for an empty area. -/
theorem outFits_direct_false : outFitsAt (prog inputOF) "g4" 15 = false ∧
    outFitsAt (prog inputOF) "g4" 16 = true ∧ outFitsAt (prog input) "g" 0 = true := by
  have h := checksOF_true
  simp only [checksOF, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.2, h.1.2, h.2⟩

/-! ## Negative witness: `indSig` (the callee's stack-parameter locations differ from the site's) -/

/-- An `sret` function with ten `i64` parameters: x8, x0-x7 and one stack slot. -/
def srcHS : String := "function %hs(i64 sret, i64, i64, i64, i64, i64, i64, i64, i64, i64) system_v {
block0(v0: i64, v1: i64, v2: i64, v3: i64, v4: i64, v5: i64, v6: i64, v7: i64, v8: i64, v9: i64):
    store notrap aligned v9, v0
    return
}
"

/-- `%hs` declared, and an indirect call with its parameter types but no `sret`: x0-x7 and two
stack slots. -/
def srcF2 : String := "function %f2(i64, i64) system_v {
    sig1 = (i64, i64, i64, i64, i64, i64, i64, i64, i64, i64) system_v
    fn0 = %hs(i64 sret, i64, i64, i64, i64, i64, i64, i64, i64, i64) system_v
block0(v0: i64, v1: i64):
    call_indirect sig1, v0(v1, v1, v1, v1, v1, v1, v1, v1, v1, v1)
    return
}
"

def specIS : LinkSpec := specOf [srcHS, srcF2] ["hs", "f2"]
def fileIS : ByteArray := fileOf specIS
def inputIS : SemanticStackBound.CompilerInput := SemanticCompilerWith.input lower specIS true
def resIS : Res := specIS.input0.resultsProductionWith lower true

def i64p : Clif.AbiParam := { ty := .i64 }
/-- `%f2`'s indirect-call signature and `%hs`'s. -/
def sig1 : Clif.Signature :=
  { params := List.replicate 10 i64p, returns := [], callConv := some .systemV }
def sigHS : Clif.Signature :=
  { params := { ty := .i64, purpose := .sret } :: List.replicate 9 i64p, returns := [],
    callConv := some .systemV }

def checksIS : Bool :=
  !(SemanticCompilerWith.attemptT lower specIS fileIS).toBool &&
    failsWith (TypedStockShared.stockFailsRI specIS resIS) "f2" "indScope/indSig" &&
    ((prog inputIS).func? "hs").map (·.sig) == some sigHS &&
    decide (sig1 ∈ indSigs (((prog inputIS).func? "f2").getD default))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem checksIS_true : checksIS = true := by native_decide -- witness: native_decide

/-- The offsets of the stack-passed parameters among `locs`. -/
def stackOffs (locs : List ArgLoc) : List Nat :=
  locs.filterMap fun | .stack o => some o | .reg _ => none

/-- **`%f2`'s indirect call may enter `%hs`** (same parameter types, `%hs` declared), **and their
argument locations differ**: x8, x0-x7 and one stack slot against x0-x7 and two. -/
theorem locs_differ : LinkSys.IndTyMatch sig1 { name := "hs", sig := sigHS, blocks := [] } ∧
    stackOffs (locsOf sig1) = [0, 8] ∧ stackOffs (locsOf sigHS) = [0] ∧
    locsOf sig1 ≠ locsOf sigHS := by
  have h1 : stackOffs (locsOf sig1) = [0, 8] := by native_decide -- witness: native_decide
  have h2 : stackOffs (locsOf sigHS) = [0] := by native_decide -- witness: native_decide
  refine ⟨by decide, h1, h2, fun h => ?_⟩
  rw [h] at h1
  rw [h1] at h2
  cases h2

/-- **`indSig` rejects a callee whose stack-parameter locations differ from the site's**: the typed
route fails (`attemptT` errs) and its failures (`stockFailsRI`) name `%f2` with
`indScope/indSig`. -/
theorem indSig_negative : (∃ m, SemanticCompilerWith.attemptT lower specIS fileIS = .error m) ∧
    (∃ e ∈ TypedStockShared.stockFailsRI specIS resIS, e.1 = "f2" ∧ "indScope/indSig" ∈ e.2) ∧
    ((prog inputIS).func? "hs").map (·.sig) = some sigHS ∧
    sig1 ∈ indSigs (((prog inputIS).func? "f2").getD default) := by
  have h := checksIS_true
  simp only [checksIS, failsWith, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, e, he, hn, hd⟩, hs⟩, hm⟩ := h
  refine ⟨?_, ⟨e, he, hn, hd⟩, hs, hm⟩
  cases r : SemanticCompilerWith.attemptT lower specIS fileIS with
  | error m => exact ⟨m, rfl⟩
  | ok f => rw [r] at ha; cases ha

end E2E.OutFitsR1Witness
