import FV.Backend
import FV.Backend.ReturnPinProduction
import FV.Opt.Legalize128Pass
import FV.Opt.LegalExn
import FV.Opt.ConstPhiSelect
import FVTest.Opt.Common
import FVTest.Backend.StockConfig
import FVTest.Backend.I128Native
import FVTest.Backend.AllocChoice
import FVTest.Backend.CraneliftInput
import FV.Backend.Proof.LowerSimUCheck
import FV.Backend.Proof.LowerSimUCheckTC
import FV.Compile.SubsetTC
import FV.E2E.RegLevelFrameSaved
import FV.E2E.RegLevelUTry
import FV.E2E.RegLevelLeafKeep
import FV.E2E.DeadCleanupPipeline
import FV.E2E.VmctxLeafFinal
import FV.E2E.FmaLeafFinal
import FV.E2E.IreduceLeaf
import FV.E2E.I128LogicLeaf
import FV.E2E.I128CountLeaf
import FV.E2E.I128ShiftLeaf
import FV.E2E.I128ArithLeaf
import FV.E2E.I128StackFinal
import FV.E2E.I128OverflowLeaf
import FV.E2E.I128Cmp
import FV.E2E.I128CmpBranch
import FV.E2E.I128Bmask
import FV.E2E.I128Select
import FV.E2E.I128Extrema
import FV.E2E.I128FloatSelect
import FV.E2E.I128SelectMulti
import FV.E2E.I128SelectConst
import FV.E2E.I128BranchLeaf
import FV.E2E.I128SplitLeaf
import FV.E2E.I128IncomingPair
import FV.E2E.HalfwordPlanCorrect
import FV.E2E.MixedSpillCorrect
import FV.Backend.MixedSpill
import FV.E2E.PreserveAllCorrect
import FV.Backend.PreserveAll
import FV.E2E.I128LiteralBits
import FV.E2E.I128AmodesLeaf
import FV.E2E.I128CmpImm
import FV.E2E.I128CmpExtend
import FV.E2E.I128ConcatSplit
import FV.E2E.I128WideUnaryLeaf
import FV.E2E.I128StackTrap
import FV.E2E.IncomingArgSpFinal
import FV.E2E.ProbeOffFinal
import FV.E2E.ProbeOffMemFinal
import FVTest.Backend.FnVerdict
import FV.Opt.Retype
import FV.Opt.MidValCond
import FV.Link.ConstPhiCompile
import FV.Link.MidPairDefs
import FV.Link.MidPairSymsDefs
import FV.E2E.SrcScopeDefs
import FV.E2E.LinkOwnFramesDefs
import FV.E2E.OutFitsIDefs

/-!
`lake exe lean-backend <in.clif> <out.o|out.s> [--traps <out.json>] [--rules <out.txt>]
[--dump <dir>] [--regalloc lean|regalloc2|spill|stack|regalloc2-small] [--personality <sym>]
[--opt [--opt-* options]]`: compile every function of a `.clif` file with the
Lean backend (`FV/Backend.lean`). Register allocation: `regalloc2` (default, as Cranelift: the
external `lean-regalloc` oracle, `$LEAN_REGALLOC` or `rust/target/release/lean-regalloc`, given
the code in the form Cranelift's lowering hands to regalloc2 (vreg numbering, `args`, calls to
`sret` callees: `FVTest/Backend/CraneliftInput.lean`); every allocation validated by the Lean checker `checkAlloc`
with the spill allocation as fallback, `docs/contracts/regalloc.md`; with `$FV_RA_OUT` set, the
answers are written there; with `$FV_RA_DIAG` set, one line per function is appended there: the
code regalloc2 was given and the allocation lowered), `lean` (the Lean allocator `leanAlloc`,
`FV/Backend/LinearScan.lean`, validated the same way, `FVTest/Backend/AllocChoice.lean`),
`spill` (the fallback for every function), `stack` (the
stack-slot baseline), or `regalloc2-small` (regalloc2 with the 10-register stress environment
`smallEnv`, for testing spill code). If the output path ends in `.o`, write an ELF relocatable object encoded
by the Lean encoder (`FV/Backend/{Encode,Obj}.lean`, no assembler); otherwise write assembly
text (for `llvm-mc`, the encoder's test oracle). Optionally write the function/trap table that
`clif-native --functions-obj` reads (`--traps`), the names of the ISLE rules that fired
(`--rules`, one per line), and per function `name.bin`/`name.relocs.json`/`name.traps.json`
into `dir` (`--dump`, the schema of `clif2obj`'s dumps). Functions the backend does not
support are listed on stderr (and in the table), as is every fired rule outside the
emitter-subset closure (`Isle.Aarch64.Closure.rules`). Exit status 0 unless the arguments are
wrong, the input cannot be read, or encoding fails (an encoder or backend bug; the message
names the function and instruction). With `--opt`, every function is first optimised by the
Lean mid-end (`Opt.optimizeExe`, the executable compiler's mid-end, `docs/contracts/midend.md`;
options in `FVTest/Opt/Common.lean`).
With `--personality <sym>` (`cargo fv`: `rust_eh_personality`), functions with landing pads
(`try_call`) get cg_clif's LSDA and a `zLPR` CIE with that personality routine
(`FV/Backend/Obj.lean`); without it their landing pads have no LSDA (as Cranelift's own
objects, which leave the LSDA to the embedder).

Every function that mentions `i128` is first legalised by `Opt.Legalize128` (rewritten to
plain `i8..i64` CLIF before the mid-end and the backend). A legalised function the validator
`Opt.Legal.checkW` accepts is covered by `E2E.backend_correct_legal_wide` and treated like any other
function (`InSubset` and `lowerCheck` decided on the legalised form); a rejected one is
reported unverified ("i128 legalized (outside backend_correct: …)"). Under `--opt` with the
proven rule sets (`--opt-proven-only`) a legalised function is covered by
`E2E.backend_correct_legal_opt_wide` (the legalisation composed with the mid-end), every other by
`E2E.backend_correct_opt_exe` (`call_indirect`, `try_call`, `try_call_indirect` included); with
unproven rules every legalised function is reported unverified. The unwinding of a legalised
function with a `try_call` is covered by `E2E.backend_correct_legal_unwind_any` when the
handler-edge check `Opt.Legal.exnOk` and the unwinding theorem's checks pass (dead cleanup,
no `--opt`). Under `--opt` with the proven rule sets, the unwinding of a function that is not
legalised is covered by `E2E.backend_correct_opt_exe_cleanup_unwind_any` (without dead cleanup
`E2E.backend_correct_opt_exe_unwind_any`) when its compiled form is the mid-end's output on its
source function and the unwinding theorem's checks pass on the optimised function; a legalised
one by `E2E.backend_correct_legal_opt_unwind_any` (dead cleanup) when its compiled form is the
mid-end's output on the source function's legalisation, which `Opt.Legal.check` and
`Opt.Legal.exnOk` accept, and the checks pass.

Constant-phi removal (#990): after the `i128` legalisation and before the mid-end and the
backend, every function goes through `Opt.ConstPhi.run` (Cranelift's `eliminate_unreachable_code`
and `remove_constant_phis`, which Cranelift runs at every optimisation level) when the pass changes
it and its output, printed after the file's header, parses back to itself
(`Opt.ConstPhi.select`, the decision `link-check` and `lean-link` take, `FnInput.cp`). A
function the pass changed is covered by the theorems above composed with the pass
(`FV/E2E/PassX.lean` at `T := Opt.ConstPhi.run`, with `--opt` at `T := Opt.ConstPhi.runOpt cfg`):
`E2E.backend_correct_pass{,_cleanup}`, `backend_correct_pass_finalTCF`,
`backend_correct_legal_pass_wide{,_cleanup}`, `backend_correct_pass{,_cleanup}_unwind_any`,
`backend_correct_legal_pass_unwind_any`, and in general `E2E.pass_lift`. On the Stock path
(`compileFileReturnPinWhen` enabled) the Stock theorem `backend_correct_world_niX_semantic_return_pins`
is composed with them (#1100, `FV/E2E/SemanticReturnPinsPass.lean`):
`E2E.backend_correct_legal_wide_semantic_return_pins`, `backend_correct_pass_semantic_return_pins`
and `backend_correct_legal_pass_wide_semantic_return_pins`; on the typed path (outside subset E,
dead cleanup) so are the typed theorems (#1112, `FV/E2E/PassTypedCleanup.lean`):
`E2E.backend_correct_pass_{final_cleanupT,world_cleanupTC,world_cleanupTCF}`,
`backend_correct_legal_wide_…` and `backend_correct_legal_pass_wide_…` (`FVTest.Backend.FnVerdict`).

With `--settings <request.json> --settings-receipt <receipt.json>` (the proved settings mode),
the settings of a Cranelift filetest are compiler input:
settings the proved compiler does not implement reject the request (exit 3) or, per function,
the function's output (`StockConfig.admit`; "compiled, not for these settings: …"). The
receipt lists the proof coverage of each output. Without `preserve_frame_pointers`
a leaf that needs no frame is compiled without one (`Backend.frameless`); it is covered by
`E2E.backend_correct_final_cleanup_leaf` (normal-return form: the leaf makes no call) when its
code passes `FnAsm.leafChk` and its arguments are in registers (`E2E.regArgsB`), which stderr and
the receipt (`theorem`, `frameless_leaf`) state. `scripts/stock-compiler-compare.py`
counts the outputs of this mode that are identical to stock and covered (the honest metric).

A function inside the theorem's scope whose size is over the validation budget
(`Backend.validationBudget`, blocks × values) is compiled without running the lowering
validator and listed as `compiled, unverified (validation budget)`; an `i128`-legalised function
whose legalisation is over the same budget is not checked by the legalisation validator
(`Opt.Legalize128.overCheckBudget?`) and is listed unverified with that reason. A function
whose instructions × blocks exceed the compile budget (`compileBudget`) is not compiled
(`unsupported: compile budget: …`). With `--skip-unverified` (`cargo fv` under `--lean-link`,
which keeps cg_clif's code for every unverified function), a function whose verdict is
unverified before it is compiled (the legalisation's reason, or over the validation budget) is
not compiled and is listed `not compiled (--skip-unverified), unverified (…)` with the reason it
would get compiled.

With `--midval-opt <g.opt.clif>` (#1119; `cargo fv` passes Cranelift's optimised dump of a function
whose dump header says `opt_level` is not `none`): for the input's one function `f` and the
same-named function `g` of that file, `lean-backend` runs `Opt.MidVal.emitC (Opt.ConstPhi.run f) g`
and decides `Opt.MidVal.checkCertC (Opt.ConstPhi.run f) g cert hints` itself, and `Link.midPairB`
on the two functions after constant-phi removal and the `i128` legalisation (`FnInput.cp`: the
pair `link-check` re-decides for its binary theorem `…_mid`). When both hold, and link-check's
`outFits` check over the invoked externs (`LinkSys.OkTRI`, `outFitsIWithB`, #1086) is no worse
for `g` than for `f` (`outScopeLeB`, below: an extern `g` invokes whose stack arguments do not fit
`g`'s area is one `f` invokes and whose arguments do not fit `f`'s; a fold that drops `g`'s only
call of a stack-argument extern it still declares keeps it, #1152), `g` is
compiled in place of `f`, and when `g`'s verdict is a theorem that composes with the validator
(`FVTest.Backend.FnVerdict.midvalVerdict`; with a `try_call`, also its unwinding theorem) the
function is reported verified by the theorem through the validator
(`E2E.backend_correct_midval_*`, `FV/E2E/MidValPass.lean`, `MidValPassLegacy.lean`), about the
source function (`.unopt.clif`). When the checks reject the pair but the validator's hoisting mode
accepts it (`Link.hoistCopy` on the same pair as `Link.midPairB`: Cranelift hoisted a
`symbol_value`, `tls_value` or `func_addr` out of a loop, so the simulation holds only at a symbol
table where the compared copy's global values resolve), `g` is compiled as well, under the same
conditions, and reported verified by its own theorem, about the optimised function
(`FVTest.Backend.FnVerdict.midvalSymsVerdict`): `link-check` (`…_midS`) and `lean-link`
(`…MidS`) decide the premise at the executable's symbol table and carry it to the source
function. Otherwise `f` is compiled exactly as without the option (same
objects, same lines). One more line says which: `%name: midval: validated (…)`, `%name: midval:
validated at link level (…)`, or
`%name: midval: rejected (…)` / `validated, not composed (…)`, `…; compiled from the .unopt.clif as
without --midval-opt`. Only in the default mode (dead cleanup; no `--opt`,
`--settings` or `--pipeline-t`). The effects of a compilation are deferred (`Act`) so that the one
not kept leaves no trace.

`lean-backend --serve` (`cargo fv`, #1290): a worker that runs many compilations in one process,
saving the process start (the module initialisers, about 19 ms of CPU per run). It first writes
the line `\x1eFV-SERVE-READY` on stdout. Each request on
stdin is a header line `FV-SERVE <nonce> <nenv> <nargs>`, then `nenv` lines `K=V` (overrides of
the environment variables this file reads: `FV_RA_OUT`, `FV_RA_DIAG`, `FV_PIPELINE_T`) and
`nargs` lines, the arguments of one `lean-backend` run. The worker runs `mainWith` on them, the
code of a fresh process (no state outlives a request: the compilation's mutable state is created
per run, and the environment is read through `Opts.getEnv`), writes the run's output to its own
stdout and stderr as the process would (an uncaught exception as the runtime prints it, exit
status 1), and ends the request with the line `\x1eFV-SERVE-END <nonce>` on stdout and
`\x1eFV-SERVE-END <nonce> <exit status>` on stderr. End of input ends the worker (exit 0).
-/

open Backend

def usage : String :=
  "usage: lean-backend <in.clif> <out.o|out.s> [--traps <out.json>] [--rules <out.txt>] [--dump <dir>] [--regalloc lean|regalloc2|spill|stack|regalloc2-small] [--personality <sym>] [--opt] [--dead-cleanup|--no-dead-cleanup] [--pipeline-t] [--skip-unverified] [--midval-opt <g.opt.clif>] [--settings <request.json> --settings-receipt <receipt.json>]"

/-- The rules the end-to-end theorem covers: the emitter-subset closure, and the `try_call`
rules of `lower_branch` (ids 1034 `bl`, 1035 GOT + `blr`: `Backend.Proof.tryRootRule`, proven by
`tryRulesCorrect`; 1036 `try_call_indirect`: `Backend.Proof.tryIndRootRule`, proven by
`tryIndRulesCorrect`), which are outside the generated closure (its opcodes have no
`try_call`). -/
def closureIds : Std.HashSet Isle.RuleId :=
  Isle.Aarch64.Closure.rules.foldl (fun s r => s.insert r.rule) ({} : Std.HashSet Isle.RuleId)
    |>.insert 1034 |>.insert 1035 |>.insert 1036

structure Opts where
  traps : Option String := none
  rules : Option String := none
  dump : Option String := none
  /-- `--regalloc`; default `regalloc2`. -/
  regalloc : Option String := none
  opt : Option Opt.Config := none
  personality : Option String := none
  /-- `--settings <request.json>` (with `--settings-receipt <receipt.json>`): the proved settings
  mode. Admission is checked per function (`StockConfig.admit`); the receipt
  also records whether a correctness theorem applies to the emitted artifact. -/
  settings : Option String := none
  settingsReceipt : Option String := none
  deadCleanup : Bool := true
  /-- `--pipeline-t` (or `FV_PIPELINE_T=1`): compile with `E2E.LinkCheck.pipeT`'s pipeline (the
  D0 lowering, no dead cleanup, no Stock routes), the compiler `crate_correct_inScope` covers.
  Only for regenerating `crate-proofs/Crates/InScopeInputs` (`scripts/regen-crate-proofs.sh`). -/
  pipelineT : Bool := false
  /-- `--skip-unverified` (#1074): in the default mode (no `--opt`,
  `--settings` or `--pipeline-t`), a function whose verdict is unverified before it is compiled
  is not compiled (`preUnverifiedOf`). `cargo fv` passes it under `--lean-link`, where an
  unverified function's code is never used. -/
  skipUnverified : Bool := false
  /-- `--midval-opt <g.opt.clif>` (#1119): Cranelift's optimised dump of the function of the
  input (cg_clif's `.unopt.clif`, one function). `lean-backend` decides
  `Opt.MidVal.checkCertC (Opt.ConstPhi.run f) g cert hints` itself (the certificate and hints from
  `Opt.MidVal.emitC`) and, when it holds and the theorem of the compiled `g` composes with the
  validator (`FVTest.Backend.FnVerdict.midvalVerdict`), compiles `g` and names the theorem through
  the validator, about the source function `f`; otherwise it compiles `f` exactly as without the
  option. Only in the default mode (dead cleanup; no `--opt`, `--settings` or
  `--pipeline-t`). -/
  midvalOpt : Option String := none
  /-- The overrides of the environment variables read through `Opts.getEnv` (`--serve`: the
  request's `K=V` lines); empty in a fresh process. -/
  env : List (String × String) := []

/-- The environment variables a `--serve` request may override: those `Opts.getEnv` reads. -/
def servedEnv : List String := ["FV_RA_OUT", "FV_RA_DIAG", "FV_PIPELINE_T"]

/-- The value of the environment variable `k` for this run: the request's override (`--serve`),
else the process environment. -/
def Opts.getEnv (o : Opts) (k : String) : IO (Option String) :=
  match List.lookup k o.env with
  | some v => pure (some v)
  | none => IO.getEnv k

/-- A deferred effect of a compilation (`runCore`): `run` replays the effects of the compilation
it keeps, in order, and drops those of a compilation of `g` it does not keep (`--midval-opt`). -/
inductive Act where
  | err (s : String)
  | file (p : System.FilePath) (c : String)
  | bin (p : System.FilePath) (b : ByteArray)
  | mkdir (p : System.FilePath)

def Act.run : Act → IO Unit
  | .err s => IO.eprintln s
  | .file p c => IO.FS.writeFile p c
  | .bin p b => IO.FS.writeBinFile p b
  | .mkdir p => IO.FS.createDirAll p

/-- The compile budget's size measure of a function (#1074): instructions (statements and
terminators) × blocks. After #1074's fixes (`Backend.repAt_eq_chain`, `Opt.Legal.checkW_eq_F`)
the super-linear parts of compiling a function are the emission check's queries (one per branch,
handler and alias) times the forwarding chains and label runs each walks, `MachBuffer`'s
erasures (one per removed branch) times the lines, and the relaxation rounds times the lines. -/
def compileCost (f : Clif.Function) : Nat :=
  (f.blocks.length + (f.blocks.map (·.body.length)).sum) * f.blocks.length

/-- The compile budget: a function whose `compileCost` exceeds it is not compiled (`cargo fv`
keeps cg_clif's code). The largest function measured, ruint's
`bits::tests::test_primitive_shifts` (2,242,370,287), compiles in about 18 min. -/
def compileBudget : Nat := 20000000000

/-- The reason `f` is not compiled: over the compile budget. -/
def overCompileBudget? (f : Clif.Function) : Option String :=
  let c := compileCost f
  if c > compileBudget then
    some s!"compile budget: {c} instructions × blocks > {compileBudget}"
  else none

/-- The verdict `compileFileWithLowering` gives a function before compiling it, when that verdict
is unverified: its kind (as `run` prints it) and reason, with `compileFileWithLowering`'s
precedence. `pre` is the function's reason from the legalisation (`preUnverified`); a function
over the validation budget (`overBudget?`) gets the scope reason (`unverifiedReason?`) if any,
else the budget's. Every other unverified reason is decided on the compiled code. -/
def preUnverifiedOf (pre : Option String) (f : Clif.Function) : Option (String × String) :=
  match pre, overBudget? f with
  | some r, _ => some ("outside backend_correct", r)
  | none, some b => some ((unverifiedReason? f).elim ("validation budget", b) ("outside backend_correct", ·))
  | none, none => none

/-- One function's allocation as the backend lowered it: the prepared VCode `vcp`, the
allocation `rf` with `lowerRFunc vcp rf = .ok af` (`lowerAllocReady_eq`, `lowerAlloc_eq`), `af`,
and whether `checkAlloc vcp rf` accepted `rf` while allocating (`false` for the spill fallback,
which `allocResult` lowers without the checker); `none` without an `RFunc` (the stack allocator)
or when `prepare` failed. -/
abbrev AllocRecord := Option (VCode × RFunc × AFunc × Bool)

/-- `allocResult vcp ra` (the same choice, by its definition), with whether `checkAlloc` accepted
the allocation it returns. -/
def allocChecked (vcp : VCode) (ra : Except String RFunc) : RFunc × Bool :=
  match ra with
  | .ok rf =>
    if (checkAlloc vcp rf).isOk then
      match lowerRFunc vcp rf with
      | .ok _ => (rf, true)
      | .error _ => (spillAlloc vcp, false)
    else (spillAlloc vcp, false)
  | .error _ => (spillAlloc vcp, false)

theorem allocChecked_fst (vcp : VCode) (ra : Except String RFunc) :
    (allocChecked vcp ra).1 = allocResult vcp ra := by
  cases ra with
  | error e => rfl
  | ok rf =>
    unfold allocChecked allocResult
    by_cases hc : (checkAlloc vcp rf).isOk = true
    · simp only [hc, ↓reduceIte]
      cases lowerRFunc vcp rf <;> rfl
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]

/-- The flag is `checkAlloc`'s acceptance of the allocation returned. -/
theorem allocChecked_snd {vcp : VCode} {ra : Except String RFunc}
    (h : (allocChecked vcp ra).2 = true) : (checkAlloc vcp (allocChecked vcp ra).1).isOk = true := by
  cases ra with
  | error e => simp [allocChecked] at h
  | ok rf =>
    unfold allocChecked at h ⊢
    by_cases hc : (checkAlloc vcp rf).isOk = true
    · simp only [hc, ↓reduceIte] at h ⊢
      cases hl : lowerRFunc vcp rf with
      | ok af => simpa [hl] using hc
      | error e => simp [hl] at h
    · simp [hc] at h

/-- Which allocation `lowerAllocReady vcp ra` lowers, and why (`FV_RA_DIAG`). -/
def allocVerdict (vcp : VCode) (ra : Except String RFunc) : String :=
  match ra with
  | .error e => s!"no answer: {e}"
  | .ok rf =>
    match checkAlloc vcp rf with
    | .error e => s!"checkAlloc: {e}"
    | .ok _ =>
      match lowerRFunc vcp rf with
      | .error e => s!"lowerRFunc: {e}"
      | .ok af => if emitReady af then "regalloc2" else "not emitReady"

/-- `Allocator.run`, also returning each function's `AllocRecord` (the objects the unwinding
theorems name). The `regalloc2` case is `allocateRegalloc2` with the allocation it lowers
(`allocResult vcp (readyAnswer vcp ra)`) kept; `lean-regalloc` is given `(shapeOf vcp).code`
(`CraneliftInput.shape`: regalloc2's input as Cranelift builds it, #551), its answer read back
and rebuilt against `vcp`. -/
def allocRecording (getEnv : String → IO (Option String)) (a : Allocator) (vcs : Array VCode)
    (shapeOf : VCode → CraneliftInput.Shape := fun vcp => .same vcp "") :
    IO (Array (Except String AFunc) × Array AllocRecord) := do
  match a with
  | .stack => pure (vcs.map allocate, vcs.map fun _ => none)
  | .spill =>
    let ps := vcs.map prepareChecked
    let afs := ps.map (·.bind fun vcp => lowerRFunc vcp (spillAlloc vcp))
    pure (afs, (ps.zip afs).map fun (p, af) => match p, af with
      | .ok vcp, .ok af => some (vcp, spillAlloc vcp, af, false)
      | _, _ => none)
  | .regalloc2 bin env =>
    let prepared := vcs.map prepareChecked
    let ok := prepared.filterMap (·.toOption)
    let shapes := ok.map shapeOf
    let rs : Array (Except String RFunc) ← do
      try
        match ← CraneliftInput.runLeanRegallocVia bin env shapes ok with
        | .error e => pure (ok.map fun _ => .error e)
        | .ok rs => pure (rs.map (·.bind RAResult.oracle))
      catch e => pure (ok.map fun _ => .error (toString e))
    let mut out : Array (Except String AFunc) := #[]
    let mut recs : Array AllocRecord := #[]
    let mut ans : Array String := #[]
    let diagOn := (← getEnv "FV_RA_DIAG").isSome
    let mut diag : Array String := #[]
    let mut j := 0
    for p in prepared do
      match p with
      | .error e =>
        out := out.push (.error e)
        recs := recs.push none
      | .ok vcp =>
        let ra := rs[j]?.getD (.error "lean-regalloc: missing result")
        let af := lowerAllocReady vcp ra
        out := out.push af
        recs := recs.push (af.toOption.map fun a =>
          let (rf, chk) := allocChecked vcp (readyAnswer vcp ra)
          (vcp, rf, a, chk))
        ans := ans.push <| match ra with
          | .ok rf =>
            if raAnswerRoundTrip vcp rf then raAnswerJson vcp rf
            else raFailJson vcp.name "the answer does not rebuild the allocation"
          | .error e => raFailJson vcp.name e
        if diagOn then
          diag := diag.push s!"{vcp.name}\t{(shapes[j]?.map (·.why)).getD ""}\t{allocVerdict vcp ra}"
        j := j + 1
    -- `cargo fv --keep-temps`: regalloc2's answers, for `cargo fv link-proof` and `lean-link`
    -- (which rebuild the allocations from them, as for the Lean allocator's)
    if let some p ← getEnv "FV_RA_OUT" then
      IO.FS.writeFile p ("{\"functions\":[" ++ ",".intercalate ans.toList ++ "]}\n")
    -- debugging aid (#551): per function, the code regalloc2 was given and the path taken
    if let some p ← getEnv "FV_RA_DIAG" then
      let h ← IO.FS.Handle.mk p .append
      for l in diag do h.putStrLn l
    pure (out, recs)

/-- `allocRunOfName? n` with the `AllocRecord`s: the Lean allocator (`n = "lean"`:
`allocateLeanAnswers`, writing the answers to `$FV_RA_OUT` when set) records its allocation as
the `regalloc2` case does (`allocResult vcp (readyAnswer vcp ra)` with `ra = leanAlloc vcp`);
other names run `allocRecording a`. -/
def allocRecordingNamed (getEnv : String → IO (Option String)) (n : String) (a : Allocator)
    (vcs : Array VCode) (shapeOf : VCode → CraneliftInput.Shape := fun vcp => .same vcp "") :
    IO (Array (Except String AFunc) × Array AllocRecord) := do
  if n != "lean" then return ← allocRecording getEnv a vcs shapeOf
  let (afs, ans) := allocateLeanAnswers vcs
  if let some p ← getEnv "FV_RA_OUT" then
    IO.FS.writeFile p ("{\"functions\":[" ++ ",".intercalate ans.toList ++ "]}\n")
  let recs := (vcs.zip afs).map fun (vc, af) => match prepareChecked vc, af with
    | .ok vcp, .ok af =>
      let (rf, chk) := allocChecked vcp (readyAnswer vcp (leanAlloc vcp))
      some (vcp, rf, af, chk)
    | _, _ => none
  pure (afs, recs)

/-- The first check of the unwinding theorem (`E2E.backend_correct_final_cleanup_unwind_any`, or
`E2E.backend_correct_final_unwind_any` without dead cleanup) that fails for a compiled function
`f` with a `try_call`, on the objects the theorem names: the lowering `vc` of `f` (`unwCheck`, the
exceptional-edge half of `lowerCheckU`; `lowerCheck` ran during compilation), the prepared
VCode and the allocation (`savedCheck vcp rf`), the allocated function and its final code
(`padsNonzeroB af fa`). `callSites`/`unwindRows` succeed for every compiled function
(compilation fails otherwise). The `_any` theorems have no premise on the calls of the last
block (#622: the call-site bridge `siteAt_any` holds for every block since #553), so the former
check `lastCallsOk` is not run; it is a pure check on the compiled objects, so dropping it
changes no generated code. With `tc` (a function with typed `try_call`s,
`Compile.functionETC`; #585): the same checks with the class-aware validator `unwCheckTC` over
`lowerCheckTC`'s recording (`loweringUTC_of_check`) in place of `unwCheck`; no unwinding theorem
covers typed `try_call`s yet. -/
def unwindCheckFailure? (f : Clif.Function) (rec : AllocRecord) (fa? : Option FnAsm)
    (tc : Bool := false) : Option String :=
  match lowerFunction f with
  | .error _ => some "lowerFunction"
  | .ok vc =>
    if tc && !(Compile.functionETC f && Proof.Driver.unwCheckTC f vc) then some "unwCheckTC"
    else if !tc && !Proof.Driver.unwCheck f vc then some "unwCheck"
    else match rec, fa? with
      | some (vcp, rf, af, _), some fa =>
        if !savedCheck vcp rf then some "savedCheck"
        else if !Proof.padsNonzeroB af fa then some "padsNonzeroB"
        else none
      | _, _ => some "no lowerRFunc allocation (allocator)"

/-- The typed theorems' premises on the objects `lean-backend` emitted for a function `f` outside
subset E (`FVTest.Backend.FnVerdict`, typed path): `lowerFunction f = .ok vc`, the typed validator
`lowerCheckFor f vc` (`lowerCheckT`/`TC`/`TCF`), `prepare` of the cleanup stage with `prepCheck`
(`prepareChecked`; outside subset E `cleanupStage f vc = DeadCleanup.prune vc`), `checkAlloc` of
the function's allocation `rf` on that prepared code, `lowerRFunc`, and `emitFunc` at the
function's index, whose code must be the emitted one (`FnAsm.text`): `none` when all hold, else
the first that fails. The Stock routes' providers may lower a function of the typed scope too;
this re-run makes the typed theorem's `lowerFunction` premise a decided fact, whatever the route. -/
def typedRecheck (f : Clif.Function) (cleanup : Bool) (rec : AllocRecord) (fa : FnAsm) :
    Option String :=
  match lowerFunction f with
  | .error e => some s!"lowerFunction fails ({e})"
  | .ok vc =>
    if !lowerCheckFor f vc then some "lowerCheckFor rejects lowerFunction's output"
    else match prepareChecked (if cleanup then cleanupStage f vc else vc), rec with
      | .error e, _ => some s!"prepare of lowerFunction's output ({e})"
      | _, none => some "no allocation record"
      | .ok vcp, some (_, rf, _, _) =>
        if !(checkAlloc vcp rf).isOk then
          some "checkAlloc rejects the allocation on lowerFunction's prepared code"
        else match lowerRFunc vcp rf with
          | .error e => some s!"lowerRFunc on lowerFunction's prepared code ({e})"
          | .ok af => match emitFunc fa.k af with
            | .error e => some s!"emitFunc ({e})"
            | .ok fa' =>
              if fa'.text == fa.text then none
              else some "lowerFunction's pipeline does not reproduce the emitted code (a Stock route lowered it)"

/-- One compilation of the input `src` (`run`), its effects deferred to `acts`. `mid = some (n, g)`
(`--midval-opt`, `n` the file's one function, `checkCertC` decided, or with `midSyms` the hoisting
mode's `Link.hoistCopy`): `g` is compiled in place of the
source function `n`; the second component is `none` when `g`'s verdict is a theorem through the
validator (`FVTest.Backend.FnVerdict.midvalVerdict`, and the unwinding theorem through it for a
`try_call` function; with `midSyms` `g`'s own, `midvalSymsVerdict`), else why not (`run` then drops
this compilation and compiles `f`). Without
`mid` the compilation is `lean-backend`'s as before the option (#1119). -/
def runCore (input output : String) (o : Opts) (src : String)
    (mid : Option (String × Clif.Function)) (acts : IO.Ref (Array Act)) (midSyms : Bool := false) :
    IO (UInt32 × Option String) := do
  let say (s : String) : IO Unit := acts.modify (·.push (.err s))
  let wfile (p : System.FilePath) (c : String) : IO Unit := acts.modify (·.push (.file p c))
  let fin (rc : UInt32) : UInt32 × Option String :=
    (rc, mid.map fun _ => s!"lean-backend exits with {rc} on the optimised function")
  let pipelineT := o.pipelineT || (← o.getEnv "FV_PIPELINE_T") == some "1"
  let o := if pipelineT then { o with deadCleanup := false } else o
  if o.settingsReceipt.isSome != o.settings.isSome then
    say "lean-backend: --settings and --settings-receipt must be supplied together"
    return fin 2
  if o.settings.isSome && (o.opt.isSome || o.regalloc.any (· != "regalloc2") ||
      o.personality.isSome || pipelineT) then
    say "lean-backend: --settings forbids --opt, allocator overrides, --personality and --pipeline-t"
    return fin 2
  let mut proved : Option StockConfig.Config := none
  if let (some path, some receipt) := (o.settings, o.settingsReceipt) then
    let request ← match Lean.Json.parse (← IO.FS.readFile path) with
      | .ok j => pure j
      | .error e => do say s!"lean-backend: invalid settings JSON: {e}"; return fin 2
    match StockConfig.parse request with
    | .error e =>
      wfile receipt ((StockConfig.settingsReceipt request (some e) [] o.deadCleanup).pretty ++ "\n")
      say s!"lean-backend: settings the proved compiler does not implement: {e}"
      return fin 3
    | .ok c => proved := some c
  let ra := o.regalloc.getD "regalloc2"
  let some runAlloc ← allocRunOfName? ra
    | do say s!"lean-backend: unknown allocator {ra}"; return fin 2
  let alloc := (← Allocator.ofName? ra).getD .spill
  -- `--midval-opt`: the validated optimised function `g` in place of the source function
  let source0 := Clif.parseFile src
  let source : Clif.ParsedFile := match mid with
    | some (n, g) => { source0 with funcs := source0.funcs.map fun p =>
        if p.name == n then { p with func := .ok g } else p }
    | none => source0
  -- Retyping is composed on the ordinary Stock return-pin path.
  let retypeOn := proved.isNone && mid.isNone && o.opt.isNone && !pipelineT && o.deadCleanup &&
    !(source.funcs.any fun p => p.func.toOption.any fun f => f.blocks.any (·.term.isTry))
  let retyped := if retypeOn then source.funcs.filterMap fun p =>
    if p.func.toOption.any Opt.Retype.useVec128 then some p.name else none
    else []
  let prepared := if retyped.isEmpty then source else { source with funcs := source.funcs.map fun p =>
    { p with func := p.func.map Opt.Retype.prepareVec128 } }
  let lg := Opt.Legalize128.parsedFile128 prepared
  -- constant-phi removal after the legalisation, before the mid-end (#990)
  let header := Link.clifHeader src
  let lgc := Opt.ConstPhi.selectFile header lg.file
  let pf := match o.opt with | some c => Opt.optimizeParsedFile c lgc | none => lgc
  -- This metadata-only rewrite is not composed with other source transformations.
  let vmctxCandidates : List (String × (Clif.Function × VCode)) :=
    if proved.isNone || !o.deadCleanup || mid.isSome then [] else
      pf.funcs.filterMap fun p => do
        let f ← p.func.toOption
        let g ← Clif.VmctxLeaf.normalize? f
        guard ((pf.funcs.filter (·.name == p.name)).length == 1)
        guard (((source.funcs.find? (·.name == p.name)).bind (·.func.toOption)) == some f)
        guard (Backend.verifiable g)
        let raw ← (lowerFunction g).toOption
        guard (Proof.Driver.lowerCheck g raw)
        pure (p.name, (g, cleanupStageChecked true g raw))
  let normalizedFuncs := pf.funcs.map fun (p : Clif.ParsedFunction) =>
    match vmctxCandidates.lookup p.name with
    | some (g, _) => { p with func := .ok g }
    | none => p
  let pf : Clif.ParsedFile := { pf with funcs := normalizedFuncs }
  -- the compile budget (#1074): functions over it are not compiled (unsupported)
  let overCompile : List (String × String) := pf.funcs.filterMap fun p =>
    p.func.toOption.bind fun f => (overCompileBudget? f).map (p.name, ·)
  let pfc : Clif.ParsedFile :=
    { pf with funcs := pf.funcs.filter fun p => !overCompile.any (·.1 == p.name) }
  -- the mid-end theorems (`E2E.backend_correct_opt_exe`, `E2E.backend_correct_legal_opt`) cover
  -- every function, legalised ones included, for the proven rule sets
  let unv128 := match o.opt with
    | some c => if c.rules == .cranelift && c.ruleAllow == .proven then lg.unverified
      else lg.unverified ++ lg.accepted.map
        (·, "i128 legalized and optimised with unproven rules (outside backend_correct_legal_opt: --opt)")
    | none => lg.unverified
  let unvTry : List (String × String) := []
  -- `--skip-unverified` (#1074): a function unverified before it is compiled is not compiled
  let skipped : List (String × String × String) :=
    if o.skipUnverified && o.opt.isNone && proved.isNone && !pipelineT then
      pfc.funcs.filterMap fun p => p.func.toOption.bind fun f =>
        (preUnverifiedOf ((unv128 ++ unvTry).lookup p.name) f).map fun (k, r) => (p.name, k, r)
    else []
  let pfc : Clif.ParsedFile :=
    { pfc with funcs := pfc.funcs.filter fun p => !skipped.any (·.1 == p.name) }
  -- The settings checks see each function before and after `i128` legalisation.
  let clif (name : String) : List Clif.Function :=
    (source.funcs ++ pf.funcs).filterMap fun p => if p.name == name then p.func.toOption else none
  let rejected ← IO.mkRef (#[] : Array (String × String))
  -- the allocation of each function as lowered (by VCode name), for the unwinding checks
  let records ← IO.mkRef (#[] : Array (String × AllocRecord))
  let notrapCandidates : List (String × VCode) :=
    if proved.isNone || !o.deadCleanup then [] else
      pfc.funcs.filterMap fun p => do
        let f ← p.func.toOption
        guard ((vmctxCandidates.lookup p.name).isNone)
        guard (f.blocks.any fun b => b.body.any fun s => Proof.Driver.notrapLoadInst s.inst)
        let g ← (lg.file.funcs.find? (·.name == p.name)).bind (·.func.toOption)
        guard ((pfc.funcs.filter (·.name == p.name)).length == 1)
        guard (Backend.verifiable f && !lg.accepted.contains p.name &&
          !(unv128.lookup p.name).isSome && !Opt.ConstPhi.keeps header g)
        let raw ← (lowerFunction f).toOption
        guard (Proof.Driver.lowerCheck f raw)
        let candidate := cleanupStageCheckedWith true true f raw
        guard (removesNotrapLoads (cleanupStageChecked true f raw) candidate)
        pure (p.name, candidate)
  let specialCandidates := notrapCandidates.map fun (n, vc) =>
    (n, (vc, "E2E.backend_correct_final_cleanup_exL (includeNotrap := true)"))
  let specialCandidates := specialCandidates ++ vmctxCandidates.map fun (n, (_, vc)) =>
    (n, (vc, "E2E.backend_correct_vmctx_leaf"))
  let reduceTheorem := "E2E.IreduceLeaf.backend_correct_ireduce_leaf"
  let logicTheorem := "E2E.I128Logic.backend_correct_i128_logic_leaf"
  let countTheorem := "E2E.I128Count.backend_correct_i128_count_leaf"
  let shiftTheorem := "E2E.I128Shift.backend_correct_i128_shift_leaf"
  let arithTheorem := "E2E.I128Arith.backend_correct_i128_arith_leaf"
  let overflowTheorem := "E2E.I128Arith.backend_correct_i128_overflow_leaf"
  let maskTheorem := "E2E.I128Bmask.backend_correct_i128_bmask"
  let selectTheorem := "E2E.I128Select.backend_correct_i128_select"
  let extremaTheorem := "E2E.I128Extrema.backend_correct_i128_extrema"
  let floatSelectTheorem := "E2E.I128FloatSelect.backend_correct_i128_float_select"
  let multiSelectTheorem := "E2E.I128SelectMulti.backend_correct_i128_select_multi"
  let constSelectTheorem := "E2E.I128SelectConst.backend_correct_i128_select_const"
  let amodesTheorem := "E2E.I128Amodes.backend_correct_i128_amodes"
  let branchTheorem := "E2E.I128BranchLeaf.backend_correct_i128_branch_leaf"
  let splitTheorem := "E2E.I128SplitLeaf.backend_correct_i128_split_leaf"
  let incomingPairTheorem := "E2E.I128IncomingPair.backend_correct_i128_incoming_pair"
  let literalBitsTheorem := "E2E.I128LiteralBits.backend_correct_i128_literal_bits"
  let cmpTheorem := "E2E.I128Cmp.backend_correct_i128_cmp"
  let cmpBranchTheorem := "E2E.I128CmpBranch.backend_correct_i128_cmp_branch"
  let cmpImmTheorem := "E2E.I128CmpImm.backend_correct_i128_cmp_imm"
  let cmpExtendTheorem := "E2E.I128CmpExtend.backend_correct_i128_cmp_extend"
  let concatTheorem := "E2E.I128SplitLeaf.Concat.backend_correct_i128_concat_split"
  let wideUnaryTheorem := "E2E.I128WideUnary.backend_correct_i128_wide_unary"
  let stackTheorem := "E2E.I128Stack.backend_correct_i128_stack"
  let stackPairTheorem := "E2E.I128StackTrap.backend_correct_i128_stack_trap"
  let stuckStackTheorem := "E2E.I128Stack.backend_correct_i128_stack_stuck"
  let nativeLeaves := if !o.deadCleanup || mid.isSome ||
      !proved.any (fun c => !c.preserveFramePointers) then [] else
    source.funcs.filterMap fun p => do
      guard (lg.accepted.contains p.name)
      guard ((source.funcs.filter (·.name == p.name)).length == 1)
      let f ← p.func.toOption
      let thm ← if (E2E.IreduceLeaf.checkSource f).any (fun shape => shape.width.ty == .i64) then
        some reduceTheorem
      else if (f.sig.params.length == 3 || f.blocks.any fun b => b.body.any fun s =>
          s.inst matches .unary .bitrev .i128 _ | .bitcast .i128 ..) &&
          (E2E.I128Logic.checkSource f).isSome then
        some logicTheorem
      else if (E2E.I128Count.checkSource f).isSome then some countTheorem
      else if (E2E.I128Shift.checkSource f).isSome then some shiftTheorem
      else if (E2E.I128Arith.checkSource f).isSome then some arithTheorem
      else if (E2E.I128Arith.checkOverflowSource f).isSome then some overflowTheorem
      else if (E2E.I128Bmask.checkSource f).isSome then some maskTheorem
      else if proved.any (fun c => (E2E.I128Select.checkSource c.csdb f).isSome) then some selectTheorem
      else if (E2E.I128Extrema.checkSource f).isSome then some extremaTheorem
      else if (E2E.I128FloatSelect.checkSource f).isSome then some floatSelectTheorem
      else if (E2E.I128SelectMulti.checkSource f).isSome then some multiSelectTheorem
      else if (E2E.I128SelectConst.checkSource f).isSome then some constSelectTheorem
      else if (E2E.I128Amodes.checkSource f).isSome then some amodesTheorem
      else if (E2E.I128BranchLeaf.checkSource f).isSome then some branchTheorem
      else if (E2E.I128SplitLeaf.checkSource f).isSome then some splitTheorem
      else if (E2E.I128IncomingPair.checkSource f).isSome then some incomingPairTheorem
      else if (E2E.I128LiteralBits.checkSource f).isSome then some literalBitsTheorem
      else if (E2E.I128Cmp.checkSource f).isSome then some cmpTheorem
      else if (E2E.I128CmpBranch.checkSource f).isSome then some cmpBranchTheorem
      else if (E2E.I128CmpImm.checkSource f).isSome then some cmpImmTheorem
      else if (E2E.I128CmpExtend.checkSource f).isSome then some cmpExtendTheorem
      else if (E2E.I128SplitLeaf.Concat.checkSource f).isSome then some concatTheorem
      else if (E2E.I128WideUnary.checkSource f).isSome then some wideUnaryTheorem
      else if proved.any (fun c => !c.probestack && !c.unwind) &&
          (E2E.I128Stack.checkSource f).isSome then some stackTheorem
      else if proved.any (fun c => !c.probestack && !c.unwind) &&
          (E2E.I128StackTrap.checkSource f).isSome then some stackPairTheorem
      else if proved.any (fun c => !c.probestack && !c.unwind) &&
          (E2E.I128Stack.checkPastSlots f).isSome then some stuckStackTheorem
      else none
      let g ← (pfc.funcs.find? (·.name == p.name)).bind (·.func.toOption)
      guard (I128Native.abiAgrees f g)
      let vc ← (I128Native.code true f).toOption
      pure (p.name, (vc, thm))
  let specialCandidates := specialCandidates ++ nativeLeaves
  let specialUsed ← IO.mkRef (#[] : Array (String × String))
  let allocNone : Array VCode → IO (Array (Except String AFunc)) := fun vcs => do
    -- regalloc2 sees the code as Cranelift's lowering gives it (`CraneliftInput.shape`, #551)
    let byName (n : String) : Option Clif.Function :=
      (pf.funcs.find? (·.name == n)).bind (·.func.toOption)
    let shapeOf := fun (vcp : VCode) => CraneliftInput.shape (byName vcp.name) o.deadCleanup vcp
    let (afs, recs) ← allocRecordingNamed o.getEnv ra alloc vcs shapeOf
    records.set ((vcs.map (·.name)).zip recs)
    pure afs
  -- the proved settings mode: `preserve_frame_pointers` as compiler input (`Backend.frameless`),
  -- and the settings checks (`StockConfig.admit`)
  let noFrame ← IO.mkRef (#[] : Array (String × String))
  let allocDefault : Array VCode → IO (Array (Except String AFunc)) := match proved with
    | some c => fun vcs => do
      rejected.set #[]; noFrame.set #[]
      specialUsed.set (vcs.filterMap fun vc =>
        (specialCandidates.lookup vc.name).map fun (_, thm) => (vc.name, thm))
      let vcs := if specialCandidates.isEmpty then vcs else
        vcs.map fun vc => ((specialCandidates.lookup vc.name).map (·.1)).getD vc
      StockConfig.admitWith c clif rejected noFrame allocNone vcs
    | none => allocNone
  let stockOn := !pipelineT && !o.opt.isSome &&
    !(pfc.funcs.any fun p => p.func.toOption.any fun f => f.blocks.any (·.term.isTry))
  let fa ← if pipelineT then
    compileFileWith allocNone pfc (unv128 ++ unvTry) false
  else
    compileFileReturnPinWhen stockOn allocDefault pfc (unv128 ++ unvTry) o.deadCleanup
  let fa := { fa with unsupported := fa.unsupported ++ overCompile }
  -- Frameless leaves (`--settings`, `preserve_frame_pointers=false`, #1028) are inside
  -- `E2E.backend_correct_final_cleanup_leaf` when its premises on the compiled function hold:
  -- the compiled code passes `FnAsm.leafChk` (no line but `ret` names x29/x30, so it makes no
  -- call: `bl`/`blr` write x30, and so do the TLS descriptor call and `try_call`'s call) and every
  -- argument is in a register (`E2E.regArgsB`). A function without calls is unwound through by
  -- no exception, so the theorem's normal-return form covers it. Only with dead cleanup (the
  -- theorem's pipeline). Checked i128 legalization can use the same frameless backend
  -- theorem when its artifact is reproduced by the cleanup pipeline. A function
  -- constant-phi removal changed is covered by the theorem composed with the pass (`E2E.pass_lift`).
  -- With the spill fallback allocation (`AllocChecked` in place of `checkAlloc`), the theorem's
  -- `CompiledCleanupAL` form `E2E.backend_correct_final_cleanup_exL` covers it.
  let nf ← noFrame.get
  let special ← specialUsed.get
  let recs ← records.get
  let allocRecord (name : String) := (recs.find? (·.1 == name)).bind (·.2)
  let rs0 ← rejected.get
  -- Admit the stock selector's allocation only when the emitted code implements
  -- the original ordered reads and result, as checked directly on the artifact.
  let halfwordPatches : List (String × (FnAsm × String)) ← match proved with
    | some c =>
      if c.unwind || c.preserveFramePointers || mid.isSome then pure [] else
        fa.funcs.filterMapM fun a => do
          let candidate : Option (Clif.Function × Stock.Result) := do
            guard (!fa.unverified.any (·.1 == a.name) && !fa.unvalidated.any (·.1 == a.name))
            let [p] := source.funcs.filter (fun (p : Clif.ParsedFunction) => p.name == a.name) | none
            let f ← p.func.toOption
            let _ ← E2E.HalfwordPlan.checkSource f
            let result ← (Stock.lower f).toOption
            pure (f, result)
          let some (f, result) := candidate | return none
          let allocated ← alloc.runAt #[⟨result.code, result.edgeArgs⟩]
          return do
            let original ← allocated[0]?.bind Except.toOption
            let af ← (StockConfig.admit c (clif a.name) result.code original).toOption
            let asm ← (emitFunc a.k af).toOption
            let _ ← E2E.HalfwordPlan.check f asm
            pure (a.name, (asm, "E2E.HalfwordPlan.backend_correct_halfword_plan"))
    | none => pure []
  let mixedSpillPatches : List (String × (FnAsm × String)) := match proved with
    | some c =>
      if c.unwind || mid.isSome then [] else
        fa.funcs.filterMap fun a => do
          let n := a.name
          guard (!fa.unverified.any (·.1 == n) && !fa.unvalidated.any (·.1 == n))
          let [p] := source.funcs.filter (fun (p : Clif.ParsedFunction) => p.name == n) | none
          let f ← p.func.toOption
          let _ ← E2E.MixedSpill.checkSource f
          let (vc, rf, original, _) ← allocRecord n
          let moved ← Backend.MixedSpill.candidate vc rf original
          let af ← (StockConfig.admit c (clif n) vc moved).toOption
          let asm ← (emitFunc a.k af).toOption
          let q ← E2E.MixedSpill.check f asm
          guard (q.machine.size == af.frameSize)
          pure (n, (asm, "E2E.MixedSpill.backend_correct_mixed_spill"))
    | none => []
  let preserveAllPatches : List (String × (FnAsm × String)) ← match proved with
    | some c =>
      if c.unwind || mid.isSome then pure [] else
        fa.funcs.filterMapM fun a => do
          let original : Option (Clif.Function × List Nat) := do
            guard (!fa.unverified.any (·.1 == a.name) && !fa.unvalidated.any (·.1 == a.name))
            let [p] := source.funcs.filter (fun (p : Clif.ParsedFunction) => p.name == a.name) | none
            let f ← p.func.toOption
            let q ← E2E.PreserveAll.checkSource f
            pure (f, q.calls)
          let some (f, calls) := original | return none
          let some (vc, af) ← Backend.PreserveAll.candidate alloc f calls | return none
          return do
            let admitted ← (StockConfig.admit c (clif a.name) vc af).toOption
            let asm ← (emitFunc a.k admitted).toOption
            let _ ← E2E.PreserveAll.check f asm
            pure (a.name, (asm, "E2E.PreserveAll.backend_correct_preserve_all"))
    | none => pure []
  let probePatches : List (String × (FnAsm × String)) := match proved with
    | some c =>
      if c.unwind || !o.deadCleanup || mid.isSome then [] else
        fa.funcs.filterMap fun a => do
          let n := a.name
          let nativeStack := special.any fun (name, thm) => name == n && thm == stackTheorem
          let stackPair := special.any fun (name, thm) => name == n && thm == stackPairTheorem
          let stuckStack := special.any fun (name, thm) => name == n && thm == stuckStackTheorem
          guard (nativeStack || stackPair || stuckStack ||
            (rs0.any (·.1 == n) && !special.any (·.1 == n)))
          guard (!fa.unverified.any (·.1 == n) && !fa.unvalidated.any (·.1 == n))
          let f ← (source.funcs.find? (·.name == n)).bind (·.func.toOption)
          let (vcp, rf, original, _) ← allocRecord n
          let (af, asm, thm) ← if nativeStack || stackPair || stuckStack then do
            let af := { original with probes := false }
            let asm ← (emitFunc a.k af).toOption
            if stackPair then
              let _ ← E2E.I128StackTrap.check f af.frameSize asm
              pure (af, asm, stackPairTheorem)
            else if stuckStack then
              let _ ← E2E.I128Stack.checkPastSlotsArtifact f af.frameSize asm
              pure (af, asm, stuckStackTheorem)
            else
              let _ ← E2E.I128Stack.check f af.frameSize asm
              pure (af, asm, stackTheorem)
          else do
            let g ← (pf.funcs.find? (·.name == n)).bind (·.func.toOption)
            guard (f == g)
            match Backend.ProbeOff.compileAddr f a.k rf with
            | .ok patch => some (patch.af, patch.asm, "Backend.ProbeOff.backend_correct_probe_off_addr")
            | .error _ => (Backend.ProbeOff.compileMem f a.k rf).toOption.map fun patch =>
                (patch.af, patch.asm, "Backend.ProbeOff.backend_correct_probe_off_mem")
          guard ((StockConfig.probeSetting c (probeTotal af.frameSize .leaf)).toOption == some false)
          guard ((StockConfig.admit c (clif n) vcp af).isOk)
          pure (n, (asm, thm))
    | none => []
  let probePatches := probePatches ++ halfwordPatches ++ mixedSpillPatches ++ preserveAllPatches
  let rs0 := rs0.filter fun (n, _) => (probePatches.lookup n).isNone
  let fa := if probePatches.isEmpty then fa else
    { fa with funcs := fa.funcs.map fun a => ((probePatches.lookup a.name).map (·.1)).getD a }
  let incomingPairs : List (String × FnAsm) := match proved with
    | some c => fa.funcs.filterMap fun a => do
      let n := a.name
      guard (special.any fun (name, thm) => name == n && thm == incomingPairTheorem)
      guard (!fa.unverified.any (·.1 == n) && !fa.unvalidated.any (·.1 == n))
      let f ← (source.funcs.find? (·.name == n)).bind (·.func.toOption)
      let (vcp, _, original, _) ← allocRecord n
      let af ← (StockConfig.admit c (clif n) vcp original).toOption
      let asm ← (emitFunc a.k (StockConfig.argLoadsFromSp af)).toOption
      let _ ← E2E.I128IncomingPair.check f asm
      pure (n, asm)
    | none => []
  let rs0 := rs0.filter fun (n, _) => (incomingPairs.lookup n).isNone
  let fa := if incomingPairs.isEmpty then fa else
    { fa with funcs := fa.funcs.map fun a => (incomingPairs.lookup a.name).getD a }
  let probePatches := probePatches ++ incomingPairs.map fun (n, a) => (n, (a, incomingPairTheorem))
  let spPatches : List (String × FnAsm) :=
    if proved.isNone || !o.deadCleanup || mid.isSome then [] else
      fa.funcs.filterMap fun a => do
        let n := a.name
        guard (!rs0.any (·.1 == n) && !special.any (·.1 == n) &&
          !fa.unverified.any (·.1 == n) && !fa.unvalidated.any (·.1 == n))
        let f ← (source.funcs.find? (·.name == n)).bind (·.func.toOption)
        guard (!E2E.regArgsB f.sig)
        let (_, rf, _, _) ← allocRecord n
        let patch ← (Backend.IncomingArgSp.compileChecked f a.k rf).toOption
        let old := patch.legacyAsm
        guard (decide (old.name = a.name ∧ old.k = a.k ∧ old.lines = a.lines ∧
          old.size = a.size ∧ old.traps = a.traps ∧ old.alias = a.alias))
        pure (n, patch.asm)
  let fa := if spPatches.isEmpty then fa else
    { fa with funcs := fa.funcs.map fun a => (spPatches.lookup a.name).getD a }
  -- Only the artifact theorem for Cranelift's permitted FMA outcomes can
  -- clear the deterministic lowering theorem's rejection of these folds.
  let coveredFma : List String := match proved with
    | none => []
    | some c => fa.unverified.filterMap fun (n, _) => do
      let f ← (source.funcs.find? (·.name == n)).bind (·.func.toOption)
      let g ← (pf.funcs.find? (·.name == n)).bind (·.func.toOption)
      guard (f == g && mid.isNone)
      let a ← fa.funcs.find? (·.name == n)
      let (vcp, rf, _, _) ← allocRecord n
      let _ ← E2E.FmaLeaf.checkArtifact f vcp rf c.preserveFramePointers a
      pure n
  let coveredNative : List (String × String) :=
    if proved.isNone || mid.isSome then [] else
      source.funcs.filterMap fun p => do
        guard (lg.accepted.contains p.name)
        let f ← p.func.toOption
        let a ← fa.funcs.find? (·.name == p.name)
        if (E2E.IreduceLeaf.check f a).isSome then pure (p.name, reduceTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == logicTheorem) &&
            (E2E.I128Logic.check f a).isSome then pure (p.name, logicTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == countTheorem) &&
            (E2E.I128Count.check f a).isSome then pure (p.name, countTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == shiftTheorem) &&
            (E2E.I128Shift.check f a).isSome then pure (p.name, shiftTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == arithTheorem) &&
            (E2E.I128Arith.check f a).isSome then pure (p.name, arithTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == overflowTheorem) &&
            (E2E.I128Arith.checkOverflow f a).isSome then pure (p.name, overflowTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == maskTheorem) &&
            (E2E.I128Bmask.check f a).isSome then pure (p.name, maskTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == selectTheorem) &&
            proved.any (fun c => (E2E.I128Select.check c.csdb f a).isSome) then
          pure (p.name, selectTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == extremaTheorem) &&
            (E2E.I128Extrema.check f a).isSome then pure (p.name, extremaTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == floatSelectTheorem) &&
            (E2E.I128FloatSelect.check f a).isSome then pure (p.name, floatSelectTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == multiSelectTheorem) &&
            (E2E.I128SelectMulti.check f a).isSome then pure (p.name, multiSelectTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == constSelectTheorem) &&
            (E2E.I128SelectConst.check f a).isSome then pure (p.name, constSelectTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == amodesTheorem) &&
            (E2E.I128Amodes.check f a).isSome then pure (p.name, amodesTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == branchTheorem) &&
            (E2E.I128BranchLeaf.check f a).isSome then pure (p.name, branchTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == splitTheorem) &&
            (E2E.I128SplitLeaf.check f a).isSome then pure (p.name, splitTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == literalBitsTheorem) &&
            (E2E.I128LiteralBits.check f a).isSome then pure (p.name, literalBitsTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == cmpTheorem) &&
            (E2E.I128Cmp.check f a).isSome then pure (p.name, cmpTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == cmpBranchTheorem) &&
            (E2E.I128CmpBranch.check f a).isSome then pure (p.name, cmpBranchTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == cmpImmTheorem) &&
            (E2E.I128CmpImm.check f a).isSome then pure (p.name, cmpImmTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == cmpExtendTheorem) &&
            (E2E.I128CmpExtend.check f a).isSome then pure (p.name, cmpExtendTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == concatTheorem) &&
            (E2E.I128SplitLeaf.Concat.check f a).isSome then pure (p.name, concatTheorem)
        else if (nativeLeaves.lookup p.name).any (·.2 == wideUnaryTheorem) &&
            (E2E.I128WideUnary.check f a).isSome then pure (p.name, wideUnaryTheorem)
        else none
  let fa := { fa with unverified := fa.unverified.filter fun (n, _) =>
    !coveredFma.contains n && (coveredNative.lookup n).isNone }
  let leafTheorem (name : String) :=
    if lg.accepted.contains name then "E2E.backend_correct_legal_wide_cleanup_exL"
    else "backend_correct_final_cleanup_leaf"
  let legalLeafMiss? (name : String) (rf : RFunc) (a : FnAsm) : Option String := do
    let some f := ((lg.file.funcs.find? (·.name == name)).bind (·.func.toOption))
      | return "missing legalized function"
    if !Backend.verifiable f then return "legalized function outside InSubset"
    if Opt.ConstPhi.keeps header f then return "legalized function changed by constant-phi removal"
    let .ok vc := lowerFunction f | return "lowerFunction failed on the legalized function"
    if !Proof.Driver.lowerCheck f vc then return "lowerCheck rejected the legalized function"
    let .ok vcp := prepareChecked (cleanupStage f vc) | return "prepareChecked failed"
    if !(checkAlloc vcp rf).isOk then return "checkAlloc rejected the legalization's allocation"
    let .ok af := lowerRFunc vcp rf | return "lowerRFunc failed on the legalized function"
    let af := frameless false vcp af
    let .ok a' := emitFunc a.k af | return "emitFunc failed on the legalized function"
    if !(decide (a'.name = a.name ∧ a'.k = a.k ∧ a'.lines = a.lines ∧
        a'.size = a.size ∧ a'.traps = a.traps ∧ a'.alias = a.alias)) then
      return "the checked legalization pipeline does not reproduce the emitted function"
    if !Proof.formsCoveredB ⟨a.k, af.slotBase⟩ vcp then return "FormsCovered"
    none
  let leafMiss? (name : String) : Option String :=
    if !o.deadCleanup then some "no dead cleanup (backend_correct_final_cleanup_leaf's pipeline)"
    else if !(fa.funcs.find? (·.name == name)).any (·.leafChk) then
      some "FnAsm.leafChk: a line other than ret names x29/x30"
    else if !((pf.funcs.find? (·.name == name)).bind (·.func.toOption)).any (E2E.regArgsB ·.sig) then
      some "E2E.regArgsB: an argument on the stack"
    else
      match allocRecord name, fa.funcs.find? (·.name == name) with
      | some (vcp, rf, af, chk), some a =>
        if !(chk || (checkAlloc vcp rf).isOk) then some "allocation check"
        else if !Proof.formsCoveredB ⟨a.k, af.slotBase⟩ vcp then some "FormsCovered"
        else if lg.accepted.contains name then legalLeafMiss? name rf a
        else none
      | _, _ => some "missing compilation record"
  let leaves := nf.toList.filter fun p => !coveredFma.contains p.1 && (coveredNative.lookup p.1).isNone &&
    !special.any (·.1 == p.1) && fa.funcs.any (·.name == p.1) &&
    !fa.unverified.any (·.1 == p.1) && !fa.unvalidated.any (·.1 == p.1) && !rs0.any (·.1 == p.1)
  let outside := leaves.filterMap fun (n, why) => (leafMiss? n).map fun m =>
    (n, s!"{why} outside {leafTheorem n}: {m}")
  let fa := { fa with unverified := fa.unverified ++ outside }
  let coveredLeaves := (leaves.filter fun p => (leafMiss? p.1).isNone).map (·.1)
  let checkedSpecial := special.toList.filter fun (n, _) =>
    (coveredNative.lookup n).isNone && (probePatches.lookup n).isNone &&
    !fa.unverified.any (·.1 == n) && !fa.unvalidated.any (·.1 == n) && !rs0.any (·.1 == n)
  let specialMiss? (n : String) : Option String :=
    if (nativeLeaves.lookup n).isSome then some "emitted native leaf failed its artifact check"
    else match allocRecord n, fa.funcs.find? (·.name == n) with
    | some (vcp, rf, af, chk), some a =>
      if !(chk || (checkAlloc vcp rf).isOk) then some "allocation check"
      else if !Proof.formsCoveredB ⟨a.k, af.slotBase⟩ vcp then some "FormsCovered"
      else if nf.any (·.1 == n) then leafMiss? n
      else none
    | _, _ => some "missing compilation record"
  let specialOutside := checkedSpecial.filterMap fun (n, thm) =>
    (specialMiss? n).map fun why => (n, s!"outside {thm}: {why}")
  let coveredSpecial := checkedSpecial.filter fun (n, _) => (specialMiss? n).isNone
  let fa := { fa with unverified := fa.unverified ++ specialOutside }
  for n in coveredLeaves do
    say (s!"lean-backend: {input}: %{n}: frameless leaf, {leafTheorem n} " ++
      "(normal-return form: FnAsm.leafChk admits no call, so no exception unwinds through it)")
  -- The per-function verdict (#1096): a compiled function inside the theorems' scope is reported
  -- verified only by the theorem whose checkable premises `lean-backend` decided on the objects it
  -- emitted (`FVTest.Backend.FnVerdict`: the path, the theorem, the checks); a failing premise
  -- (`formsCoveredB`, `checkAlloc` of the spill fallback, the typed re-run) makes it unverified.
  -- The Stock routes run when `compileFileReturnPinWhen` is enabled (no `--opt`, no `try_call` in
  -- the file the driver compiles, `pfc`, not `--pipeline-t`; #1107:
  -- the same condition as the driver's). Their `SemanticABI.checkCalls` premise is
  -- `Backend.compileFileReturnPinWhen_checkCalls` (#1101).
  let passT := if o.opt.isSome then "Opt.ConstPhi.runOpt cfg" else "Opt.ConstPhi.run"
  -- the pass changed the (legalised) source function
  let cpOn (name : String) : Bool :=
    ((lg.file.funcs.find? (·.name == name)).bind (·.func.toOption)).any (Opt.ConstPhi.keeps header)
  let provenOpt : Bool := match o.opt with
    | some c => c.rules == .cranelift && c.ruleAllow == .proven
    | none => false
  let facts : List (String × FVTest.Backend.FnVerdict.Facts) := pf.funcs.filterMap fun p =>
    match p.func, fa.funcs.find? (·.name == p.name) with
    | .ok f, some a =>
      if fa.unverified.any (·.1 == p.name) || fa.unvalidated.any (·.1 == p.name) ||
          coveredLeaves.contains p.name || (coveredSpecial.lookup p.name).isSome ||
          coveredFma.contains p.name || (coveredNative.lookup p.name).isSome ||
          (spPatches.lookup p.name).isSome || (probePatches.lookup p.name).isSome ||
          rs0.any (·.1 == p.name) then none
      else
        let rec? := allocRecord p.name
        let scope : FVTest.Backend.FnVerdict.Scope :=
          if Compile.functionE f then .integer else if Compile.functionET f then .typedT
          else if Compile.functionETC f then .typedTC else .typedTCF
        let (record, alloc, covered) : Bool × Bool × Bool := match rec? with
          | some (vcp, rf, af, chk) =>
            (true, chk || (checkAlloc vcp rf).isOk, Proof.formsCoveredB ⟨a.k, af.slotBase⟩ vcp)
          | none => (false, false, false)
        let typed := if scope == .integer || !record then none
          else typedRecheck f o.deadCleanup rec? a
        let src? := (lg.file.funcs.find? (·.name == p.name)).bind (·.func.toOption)
        let cpSrc := src?.any fun g => (unverifiedReason? g).isNone
        -- the Stock compositions' `InSubset` of the source before constant-phi removal (#1100)
        let cpSrcE := src?.any Backend.verifiable
        some (p.name,
          { scope, path := if stockOn then .stock else .legacy, cleanup := o.deadCleanup,
            opt := o.opt.isSome, optProven := provenOpt, legal := lg.accepted.contains p.name,
            retypeVec := retyped.contains p.name,
            cp := cpOn p.name, cpSrc, cpSrcE, cpT := passT, d0 := Stock.D0.eligible f, record, alloc,
            covered, typed })
    | _, _ => none
  -- `--midval-opt` (#1119): the compiled `g`'s verdict through the validator, or why none applies
  -- (the hoisting mode: `g`'s own verdict, `midvalSymsVerdict`)
  let midRes : Option (Except String FVTest.Backend.FnVerdict.Verdict) := mid.map fun (n, _) =>
    let why (p : List (String × String)) := p.lookup n
    match facts.lookup n with
    | some x => if midSyms then FVTest.Backend.FnVerdict.midvalSymsVerdict x
      else FVTest.Backend.FnVerdict.midvalVerdict x
    | none =>
      if let some r := why fa.unsupported then .error s!"the optimised function is not compiled ({r})"
      else if let some (_, _, r) := skipped.find? (·.1 == n) then
        .error s!"the optimised function is unverified before it is compiled ({r})"
      else if let some r := why fa.unverified then .error s!"the compiled g is unverified ({r})"
      else if let some r := why fa.unvalidated then .error s!"the compiled g is not validated ({r})"
      else if coveredLeaves.contains n then .error "frameless leaf: no theorem through the validator"
      else .error "the optimised function is not compiled"
  let verdicts : List (String × FVTest.Backend.FnVerdict.Verdict) := facts.map fun (n, x) =>
    match mid, midRes with
    | some (m, _), some (.ok v) => if n == m then (n, v) else (n, FVTest.Backend.FnVerdict.verdict x)
    | _, _ => (n, FVTest.Backend.FnVerdict.verdict x)
  let fails : List (String × String) :=
    verdicts.filterMap fun (e : String × FVTest.Backend.FnVerdict.Verdict) => e.2.fail.map (e.1, ·)
  let fa := { fa with unverified := fa.unverified ++ fails }
  if let (some c, some receipt) := (proved, o.settingsReceipt) then
    let rs := rs0
    let verdict (name : String) : Lean.Json :=
      let why (p : List (String × String)) := p.lookup name
      if let some r := rs.toList.lookup name then
        Lean.Json.mkObj [("compiled", Lean.toJson (fa.funcs.any (·.name == name))),
          ("backend_correct", Lean.toJson false), ("setting_rejection", Lean.toJson r)]
      else if let some r := why fa.unsupported then
        Lean.Json.mkObj [("compiled", Lean.toJson false), ("unsupported", Lean.toJson r)]
      else if let some r := why fa.unverified then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson false), ("unverified", Lean.toJson r)]
      else if let some r := why fa.unvalidated then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson false), ("unvalidated", Lean.toJson r)]
      else if coveredFma.contains name then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson "E2E.FmaLeaf.backend_correct_fma_leaf"),
          ("source_semantics", Lean.toJson "Clif.RunLoopFma")]
      else if let some thm := coveredNative.lookup name then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson thm)]
      else if let some (_, thm) := probePatches.lookup name then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson thm)]
      else if (spPatches.lookup name).isSome then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson "Backend.IncomingArgSp.backend_correct_incoming_arg_sp")]
      else if let some thm := coveredSpecial.lookup name then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson thm)]
      else if coveredLeaves.contains name then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true),
          ("theorem", Lean.toJson (leafTheorem name)),
          ("frameless_leaf", Lean.toJson "no call (FnAsm.leafChk): the normal-return form covers it")]
      else if fa.funcs.any (·.name == name) then
        Lean.Json.mkObj [("compiled", Lean.toJson true), ("backend_correct", Lean.toJson true)]
      else Lean.Json.mkObj [("compiled", Lean.toJson false)]
    for (n, why) in rs do
      say s!"lean-backend: {input}: %{n}: compiled, not for these settings: {why}"
    wfile receipt ((StockConfig.settingsReceipt c.request none
      (pf.funcs.map fun p => (p.name, verdict p.name)) o.deadCleanup).pretty ++ "\n")
  let fa := match proved with
    | some c => if c.unwind then fa else { fa with unwind := [] }
    | none => fa
  if output.endsWith ".o" || o.dump.isSome then
    match fa.layout with
    | .error e =>
      say s!"lean-backend: {input}: encoding failed: {e}"
      return fin 1
    | .ok fbs =>
      if output.endsWith ".o" then acts.modify (·.push (.bin output (elfObject fbs fa.unwind fa.lsda o.personality)))
      if let some d := o.dump then
        acts.modify (·.push (.mkdir d))
        for (_, fb) in fbs do
          acts.modify (·.push (.bin (System.FilePath.mk d / s!"{fb.name}.bin") (wordsBytes fb.words)))
          wfile (System.FilePath.mk d / s!"{fb.name}.relocs.json") fb.relocsJson
          wfile (System.FilePath.mk d / s!"{fb.name}.traps.json") fb.trapsJson
          if let some c := proved then
            let metadata := Lean.Json.mkObj [
              ("name", Lean.toJson fb.name), ("alignment", Lean.toJson (4 : Nat)),
              ("unwind_disabled", Lean.toJson (!c.unwind)),
              ("stack_maps", Lean.toJson ([] : List String)),
              ("exception_metadata_comparison_supported", Lean.toJson false)]
            wfile (System.FilePath.mk d / s!"{fb.name}.metadata.json") (metadata.pretty ++ "\n")
  if !output.endsWith ".o" then wfile output fa.text
  if let some t := o.traps then wfile t fa.tableJson
  let names := Isle.Aarch64.program.ruleNames fa.rules
  if let some r := o.rules then wfile r (String.join (names.map (· ++ "\n")))
  for (id, n) in fa.rules.zip names do
    if !closureIds.contains id then
      say s!"lean-backend: {input}: rule {n} fired outside the emitter-subset closure"
  for (n, why) in fa.unsupported do
    say s!"lean-backend: {input}: %{n}: unsupported: {why}"
  for (n, why) in fa.unverified do
    say s!"lean-backend: {input}: %{n}: compiled, unverified (outside backend_correct): {why}"
  for (n, why) in fa.unvalidated do
    say s!"lean-backend: {input}: %{n}: compiled, unverified (validation budget): {why}"
  for (n, k, why) in skipped do
    say s!"lean-backend: {input}: %{n}: not compiled (--skip-unverified), unverified ({k}): {why}"
  -- A function with a `try_call` is inside `backend_correct_final` for the runs in which every
  -- callee of a `try_call` returns normally (callee contract `CalleeTryOk`: the results only; the
  -- exception payload registers are havocked on the normal return). Its unwinding (landing
  -- pads, the LSDA, the frame unwound by the CFI) is inside the unwinding theorem
  -- (`E2E.backend_correct_final_cleanup_unwind_any`, without dead cleanup
  -- `E2E.backend_correct_final_unwind_any`) when that theorem's checks pass on its compiled
  -- objects (`unwindCheckFailure?`). An `i128`-legalised function is inside
  -- `E2E.backend_correct_legal_unwind_any` (dead cleanup only) when, in addition, its legalisation
  -- is recomputed from the source function with the same result, and `Opt.Legal.check` and the
  -- handler-edge check `Opt.Legal.exnOk` accept it (`legalUnwOk`). Under `--opt` with the proven
  -- rule sets, a function that is not legalised is inside
  -- `E2E.backend_correct_opt_exe_cleanup_unwind_any` (without dead cleanup
  -- `E2E.backend_correct_opt_exe_unwind_any`) when its compiled form is `Opt.optimizeExe` of its
  -- source function, recomputed (`optUnwOk`), and the checks pass on the optimised function; a
  -- legalised one is inside `E2E.backend_correct_legal_opt_unwind_any` (dead cleanup only) when
  -- its compiled form is `Opt.optimizeExe` of the source function's legalisation, recomputed,
  -- which `Opt.Legal.check` and `Opt.Legal.exnOk` accept (`legalOptUnwOk`). No unwinding theorem
  -- composes unproven rule sets. A function the constant-phi removal changed (`cpOn`: its
  -- compiled form is `Opt.ConstPhi.select` of its (legalised) source function, before the
  -- mid-end) is covered by the same theorems composed with the pass (`FV/E2E/PassX.lean`:
  -- `backend_correct_pass{,_cleanup}_unwind_any`, `backend_correct_legal_pass_unwind_any`, at
  -- `T := Opt.ConstPhi.run`, with `--opt` at `T := Opt.ConstPhi.runOpt cfg`).
  let legalUnwOk (name : String) (g : Clif.Function) : Bool :=
    match (source.funcs.find? (·.name == name)).bind (·.func.toOption) with
    | some f => match Opt.Legalize128.function128Cert f with
      | .ok (g', cert) => Opt.ConstPhi.select header g' == g && Opt.Legal.check f g' cert &&
        Opt.Legal.exnOk f g' cert
      | .error _ => false
    | none => false
  let optUnwOk (name : String) (g : Clif.Function) : Bool :=
    match o.opt, (source.funcs.find? (·.name == name)).bind (·.func.toOption) with
    | some c, some f => provenOpt && Opt.optimizeExe (Opt.ConstPhi.select header f) c == g
    | _, _ => false
  let legalOptUnwOk (name : String) (g : Clif.Function) : Bool :=
    match o.opt, (source.funcs.find? (·.name == name)).bind (·.func.toOption) with
    | some c, some f => match Opt.Legalize128.function128Cert f with
      | .ok (g', cert) => provenOpt && Opt.optimizeExe (Opt.ConstPhi.select header g') c == g &&
        Opt.Legal.check f g' cert &&
        Opt.Legal.exnOk f g' cert
      | .error _ => false
    | _, _ => false
  let cpSrcOf (name : String) : Bool :=
    ((lg.file.funcs.find? (·.name == name)).bind (·.func.toOption)).any
      fun g => (unverifiedReason? g).isNone
  -- `--midval-opt`: why the compiled `g` gets no theorem through the validator (`none`: it does)
  let mut midFail : Option String := match midRes with
    | some (.error e) => some e
    | _ => none
  for (name, v) in verdicts do
    if v.thm.isNone then continue
    let some f := (pf.funcs.find? (·.name == name)).bind (·.func.toOption) | continue
    if !hasTryCall f then
      say s!"lean-backend: {input}: %{name}: {FVTest.Backend.FnVerdict.line v}"
      continue
    let legal := lg.accepted.contains name
    let why? : Option String :=
      if o.opt.isSome && !provenOpt then
        some "--opt with unproven rule sets: no unwinding theorem composes them (--opt-proven-only)"
      else if legal && !o.deadCleanup then
        some "i128 legalized: no unwinding theorem composes the legalisation without dead cleanup"
      else if o.opt.isSome && legal && !legalOptUnwOk name f then
        some "--opt, i128 legalized: not Opt.optimizeExe of the constant-phi removal of the source function's legalisation accepted by Opt.Legal.check and Opt.Legal.exnOk"
      else if o.opt.isSome && !legal && !optUnwOk name f then
        some "--opt: the compiled function is not Opt.optimizeExe of the constant-phi removal of its source function"
      else if o.opt.isNone && legal && !legalUnwOk name f then
        some "i128 legalized: Opt.Legal.check (no try_call_indirect, no call_indirect at an i128 signature) or Opt.Legal.exnOk (the handler edges) rejects"
      else if cpOn name && !cpSrcOf name then
        some "constant-phi removal: the source function is outside the scope, so no unwinding theorem composes the pass"
      else (unwindCheckFailure? f ((recs.find? (·.1 == name)).bind (·.2))
        (fa.funcs.find? (·.name == name))).map (s!"unwinding check failed: {·}")
    let unwThm := FVTest.Backend.FnVerdict.unwindThm o.deadCleanup o.opt.isSome legal (cpOn name)
      passT
    let unw0 : Except String String := match why? with
      | none =>
        if Compile.functionE f then .ok unwThm
        else .error "outside subset E: the unwinding theorems are about the integer lowering (lowerCheck), no unwinding theorem covers typed try_calls yet"
      | some why =>
        let rec? := (recs.find? (·.1 == name)).bind (·.2)
        let fa? := fa.funcs.find? (·.name == name)
        if why == "unwinding check failed: unwCheck" && Compile.functionETC f &&
            (unwindCheckFailure? f rec? fa? (tc := true)).isNone then
          .error "try_call with float values: the exceptional-edge conditions hold on the typed lowering (unwCheckTC, loweringUTC_of_check), no unwinding theorem covers typed try_calls yet"
        else .error why
    -- through the validator: the unwinding theorem through it, or `f` is compiled (#1119); the
    -- hoisting mode: `g`'s own unwinding theorem (about the optimised function, as its verdict)
    let isMid := mid.any (·.1 == name)
    let unw : Except String String := match unw0 with
      | .ok _ => if isMid && !midSyms then
          .ok (FVTest.Backend.FnVerdict.unwindMidThm legal (cpOn name) passT)
        else unw0
      | .error why => .error why
    if isMid then
      if let .error why := unw0 then
        midFail := midFail <|> some s!"try_call: no unwinding theorem for the compiled g ({why})"
    say s!"lean-backend: {input}: %{name}: {FVTest.Backend.FnVerdict.line v true unw}"
  return (0, midFail)

/-- link-check's `outFits` check over the invoked externs (`E2E.LinkCheck.outFitsIWithB F _`, the
typed Stock checker `okRWithTSRI` of `LinkSys.OkTRI`, #1086) at the stack-argument area of the
calls made (`callStack`) is no worse for `g` than for `f`, whatever the program's functions `F`
(`lean-backend` compiles one function and does not know them): every extern `g` invokes (calls
directly, or any when `g` has an indirect call) either fits `g`'s stack-argument area or is
invoked by `f` and does not fit `f`'s (`outScopeB_of_le`). An extern `g` declares but no longer
calls, `g` having no indirect call, does not count (#1152). -/
def outScopeLeB (f g : Clif.Function) : Bool :=
  let cf := E2E.LinkCheck.calledNames f
  let cg := E2E.LinkCheck.calledNames g
  let indf := E2E.LinkCheck.indFreeB f
  let indg := E2E.LinkCheck.indFreeB g
  let sf := E2E.LinkCheck.callStack f
  let sg := E2E.LinkCheck.callStack g
  g.externs.all fun e => (indg && !decide (e.2.name ∈ cg)) || E2E.LinkCheck.outFitsB e.2.sig sg ||
    ((!indf || decide (e.2.name ∈ cf)) && !E2E.LinkCheck.outFitsB e.2.sig sf)

/-- **`outScopeLeB` keeps link-check's `outFits` check over the invoked externs**: for every
program (`F`), `f` passing it at its stack-argument area gives `g` passing it at its own. The
text before #1152 concluded `outScopeB P g` from `outScopeB P f` (the check over every declared
extern), false for the narrowed `outScopeLeB` (`E2E.OutScopeLeWitness.outScopeB_of_le_old_false`). -/
theorem outScopeB_of_le {f g : Clif.Function} (h : outScopeLeB f g = true)
    (hx : f.externs = g.externs) {F : String → Option Clif.Function}
    (hf : E2E.LinkCheck.outFitsIWithB F f (E2E.LinkCheck.callStack f) = true) :
    E2E.LinkCheck.outFitsIWithB F g (E2E.LinkCheck.callStack g) = true := by
  simp only [outScopeLeB, E2E.LinkCheck.outFitsIWithB, List.all_eq_true] at h hf ⊢
  intro e he
  have h1 := h e he
  have h2 := hf e (hx ▸ he)
  revert h1 h2
  cases (F e.2.name).isSome <;> cases E2E.LinkCheck.indFreeB g <;>
    cases E2E.LinkCheck.indFreeB f <;>
    cases E2E.LinkCheck.outFitsB e.2.sig (E2E.LinkCheck.callStack g) <;>
    cases E2E.LinkCheck.outFitsB e.2.sig (E2E.LinkCheck.callStack f) <;>
    cases decide (e.2.name ∈ E2E.LinkCheck.calledNames g) <;>
    cases decide (e.2.name ∈ E2E.LinkCheck.calledNames f) <;> decide

/-- The decision of `--midval-opt` for the source text `src` and the optimised text `srcOpt`:
the function's name, `g` and `false` when `Opt.MidVal.checkCertC (Opt.ConstPhi.run f) g cert
hints` holds for the certificate and branch-condition hints `Opt.MidVal.emitC` gives, and
`Link.midPairB` holds on the pair as `link-check` re-decides it on the bundle (each function's
input after constant-phi removal and the `i128` legalisation, `FnInput.cp`/`FnInput.func`: the
program its binary theorem is about); `true` instead when one of those fails but each of the two
pairs the tools re-decide, link-check's (`FnInput.cp`) and lean-link's (the raw dumps, `f` and `g`),
passes `Link.midPairB` or the hoisting mode (`Link.hoistCopy`, which `link-check` and `lean-link`
complete at the executable's symbol table, `Link.midPairSymsB`); in both cases link-check's `outFits`
check over the invoked externs must be no worse for `g` than for `f` after constant-phi removal
(`outScopeLeB`; otherwise compiling `g` could leave the function out of the executable's region
where `f` stays in it, #1152); else why not (the function's name when there is one). -/
def midvalDecide (src srcOpt : String) :
    Except (Option String × String) (String × Clif.Function × Bool) := do
  let fs := (Clif.parseFile src).funcs
  let some p := fs.head? | throw (none, "the input has no function")
  if fs.length != 1 then throw (none, s!"the input has {fs.length} functions (only single-function files)")
  let f ← match p.func with
    | .ok f => pure f
    | .error _ => throw (some p.name, "the source function does not parse")
  if Opt.Retype.useVec128 f then
    throw (some p.name, "checked vector retyping is composed only with the original dump")
  let gs := (Clif.parseFile srcOpt).funcs
  let some k := gs.findIdx? (·.name == p.name)
    | throw (some p.name, "the optimised dump has no function of that name")
  let some q := gs[k]? | throw (some p.name, "the optimised dump has no function of that name")
  let g ← match q.func with
    | .ok g => pure g
    | .error _ => throw (some p.name, "the optimised function does not parse")
  let f' := Opt.ConstPhi.run f
  -- #1119 layer 2: the pair `link-check` decides for the binary theorem (`…_mid`)
  let fi0 : E2E.LinkCheck.FnInput := { clif := src, ra := "" }
  let fi1 : E2E.LinkCheck.FnInput := { clif := srcOpt, ra := "", k }
  let a := fi0.cp.func
  let b := fi1.cp.func
  -- every path below decides `midPairB` on link-check's pair: once
  let midCp := Link.midPairB a b
  let reg : Except String Unit := match Opt.MidVal.emitC f' g with
    | .error e => .error s!"Opt.MidVal.check rejects: {e}"
    | .ok (cert, hints) =>
      if !Opt.MidVal.checkCertC f' g cert hints then
        .error "Opt.MidVal.checkCertC rejects the emitted certificate"
      else if !midCp then
        .error "Link.midPairB rejects the pair after constant-phi removal and the i128 legalisation (link-check's pair)"
      else .ok ()
  -- the hoisting mode (`Link.hoistCopy`; `…_midS`, `…MidS` at link level) on both pairs the tools
  -- re-decide: link-check's (after the `i128` legalisation, `FnInput.cp`) and lean-link's (the raw
  -- dumps, `FnInput.src` = `f`, `g`): each must pass `midPairB` or `hoistCopy`, else `lean-link
  -- --verified` would leave the function out of the region where `f` stays in it
  let pairOk := fun (a b : Clif.Function) => Link.midPairB a b || (Link.hoistCopy a b).isSome
  let hoisted ← match reg with
    | .ok () => pure false
    | .error why =>
      if (midCp || (Link.hoistCopy a b).isSome) && pairOk f g then pure true
      else throw (some p.name, why)
  -- link-check's `outFits` check over the invoked externs (`okRWithTSRI`, #1086): never trade a
  -- function in the region for one out of it (#1152)
  if !outScopeLeB f' g then
    throw (some p.name, "g fails link-check's outFits check over the invoked externs for an extern f meets it for (outScopeLeB, #1152)")
  -- `g`'s printed CLIF parsing back to it (`Front.mkInput`: else `link-check` cannot assemble the
  -- bundle)
  let fiP : E2E.LinkCheck.FnInput := { clif := Link.clifHeader srcOpt ++ g.print, ra := "" }
  if !decide (fiP.src = g) then
    throw (some p.name, "the optimised function's printed CLIF does not parse back to it (link-check's bundle, Front.mkInput)")
  pure (p.name, g, hoisted)

/-- `lean-backend`: one compilation (`runCore`), its effects replayed. With `--midval-opt` (#1119)
in the default mode: the optimised function `g` when `checkCertC` holds and its theorem composes
with the validator, or when the hoisting mode accepts the pair and `g` is verified (`validated at
link level`), else the source function `f`, compiled exactly as without the option; an
info line `midval: …` says which and why. -/
def run (input output : String) (o : Opts) : IO UInt32 := do
  let src ← IO.FS.readFile input
  let once (mid : Option (String × Clif.Function)) (midSyms : Bool := false) :
      IO (UInt32 × Option String × Array Act) := do
    let acts ← IO.mkRef #[]
    let (rc, why) ← runCore input output o src mid acts midSyms
    pure (rc, why, ← acts.get)
  let replay (acts : Array Act) : IO Unit := acts.forM Act.run
  let some optPath := o.midvalOpt | do
    let (rc, _, acts) ← once none
    replay acts
    return rc
  let note (n : Option String) (s : String) : IO Unit :=
    IO.eprintln s!"lean-backend: {input}: {(n.map (s!"%{·}: ")).getD ""}midval: {s}"
  let plain (n : Option String) (s : String) : IO UInt32 := do
    let (rc, _, acts) ← once none
    replay acts
    note n s!"{s}; compiled from the .unopt.clif as without --midval-opt"
    return rc
  let pipelineT := o.pipelineT || (← o.getEnv "FV_PIPELINE_T") == some "1"
  if o.opt.isSome || o.settings.isSome || pipelineT || !o.deadCleanup then
    return ← plain none "not attempted (only in the default mode: dead cleanup, no --opt, --settings or --pipeline-t)"
  match midvalDecide src (← IO.FS.readFile optPath) with
  | .error (n, why) => plain n s!"rejected ({why})"
  | .ok (n, g, hoisted) =>
    let (rc, why, acts) ← once (some (n, g)) hoisted
    match rc, why with
    | 0, none =>
      replay acts
      if hoisted then
        note (some n) s!"validated at link level (Link.hoistCopy decided: the hoisting mode of Opt.MidVal; the theorem named here is about the optimised function; the claim about the source function is made only by link-check and lean-link, which decide the mode's premise, the global values of the compared copy resolving at the executable's symbol table), compiled from the optimised dump {optPath}"
      else
        note (some n) s!"validated (Opt.MidVal.checkCertC decided), compiled from the optimised dump {optPath}"
      return 0
    | _, some why => plain (some n) s!"validated, not composed ({why})"
    | rc, none => plain (some n) s!"validated, not composed (lean-backend exits with {rc} on the optimised function)"

/-- One `lean-backend` run on the arguments `args`, with the environment overrides `env`
(`Opts.env`): `main` of a fresh process, and each request of `--serve`. -/
def mainWith (env : List (String × String)) (args : List String) : IO UInt32 := do
  let rec opts (o : Opts) : List String → Option Opts
    | [] => some o
    | "--traps" :: t :: rest => opts { o with traps := some t } rest
    | "--rules" :: r :: rest => opts { o with rules := some r } rest
    | "--dump" :: d :: rest => opts { o with dump := some d } rest
    | "--regalloc" :: a :: rest => opts { o with regalloc := some a } rest
    | "--personality" :: p :: rest => opts { o with personality := some p } rest
    | "--settings" :: c :: rest => opts { o with settings := some c } rest
    | "--settings-receipt" :: c :: rest => opts { o with settingsReceipt := some c } rest
    | "--dead-cleanup" :: rest => opts { o with deadCleanup := true } rest
    | "--no-dead-cleanup" :: rest => opts { o with deadCleanup := false } rest
    | "--pipeline-t" :: rest => opts { o with pipelineT := true } rest
    | "--skip-unverified" :: rest => opts { o with skipUnverified := true } rest
    | "--midval-opt" :: g :: rest => opts { o with midvalOpt := some g } rest
    | _ => none
  let (optCfg, args) ← match Opt.parseOptArgs args with
    | .ok r => pure r
    | .error e => do IO.eprintln s!"lean-backend: {e}"; return 2
  match args with
  | i :: out :: rest =>
    match opts { opt := optCfg, env } rest with
    | some o => run i out o
    | none => do IO.eprintln usage; return 2
  | _ => do IO.eprintln usage; return 2

/-- The marker that ends the output of the `--serve` request `nonce` (`\x1e`: no line of the
backend's output starts with it, and the nonce is the request's own). -/
def serveEnd (nonce : String) : String := s!"\x1eFV-SERVE-END {nonce}"

/-- `lean-backend --serve`: run the requests on stdin one after the other (the protocol in the
module docstring); end of input ends it with exit status 0. A malformed request is an error
(exit status 1, the worker's own: `cargo fv` reports it as the run's failure). -/
partial def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let stderr ← IO.getStderr
  let line : IO String := do
    let l ← stdin.getLine
    if l.isEmpty then throw (IO.userError "lean-backend --serve: end of input inside a request")
    pure (l.dropEndWhile '\n').copy
  let rec loop : IO UInt32 := do
    let hdr ← stdin.getLine
    if hdr.isEmpty then return 0
    let (nonce, nenv, nargs) ← match (hdr.dropEndWhile '\n').copy.splitOn " " with
      | ["FV-SERVE", n, e, a] =>
        match e.toNat?, a.toNat? with
        | some e, some a => pure (n, e, a)
        | _, _ => throw (IO.userError s!"lean-backend --serve: bad request header {hdr.quote}")
      | _ => throw (IO.userError s!"lean-backend --serve: bad request header {hdr.quote}")
    let mut env : List (String × String) := []
    for _ in [0:nenv] do
      let l ← line
      match l.splitOn "=" with
      | k :: v :: rest =>
        unless servedEnv.contains k do
          throw (IO.userError s!"lean-backend --serve: {k} is not a variable a request may set")
        env := env ++ [(k, "=".intercalate (v :: rest))]
      | _ => throw (IO.userError s!"lean-backend --serve: bad environment line {l.quote}")
    let mut args : Array String := #[]
    for _ in [0:nargs] do
      args := args.push (← line)
    -- as the runtime ends a process whose `main` throws (`lean_io_result_show_error`)
    let rc ← try mainWith env args.toList catch e => do
      stderr.putStrLn s!"uncaught exception: {e}"
      pure 1
    stdout.flush
    stdout.putStrLn (serveEnd nonce)
    stdout.flush
    stderr.flush
    stderr.putStrLn s!"{serveEnd nonce} {rc}"
    stderr.flush
    loop
  stdout.putStrLn "\x1eFV-SERVE-READY"
  stdout.flush
  loop

def main (args : List String) : IO UInt32 :=
  if args == ["--serve"] then serve else mainWith [] args
