import FV.E2E.GotIdx
import FVTest.E2E.BinVerdict
import FV.E2E.GotTab
import FV.E2E.ProductionPipelineWith
import FV.E2E.LinkIdxT
import FV.Backend.Lowering.StockVoidCallNI
import FV.E2E.ReturnPinChecksWith
import FVTest.E2E.ReturnPinLinkProofWith
import FVTest.E2E.TypedLinkProofWith
import FV.Front.Read
import FVTest.E2E.LinkProof
import FVTest.E2E.SemanticLinkProofWith
import FV.E2E.BinCheckFast
import FV.Link.Image
import FV.E2E.DeadCleanupLinkCheckT
import FV.E2E.SemanticPipelineCheckT
import FVTest.E2E.TypedRouteChoice
import FV.Link.ConstPhiCompile
import FV.Link.RetypeInputDefs
import FV.E2E.StaticShare
import FV.E2E.StaticShareR
import FV.E2E.StaticShareRI
import FV.E2E.MidValExecProvenR
import FV.E2E.MidValExecProvenRI
import FV.Front.BundleFast
import FV.E2E.ReturnPinCheckIdx
import FV.Link.MidPairDefs
import FV.Link.MidPairSymsDefs

open E2E E2E.LinkCheck E2E.StackBound Lean Backend E2E.Elf E2E.BinCheck

/-- The call sites of `g` that fail the return-pin check (`LinkSys.returnPinSiteB`, #1003): the
callee (at a `blr`, every function of the program the check holds it against), the registers of
the call's result definitions and the callee's return pins. -/
def returnPinDetail (I : LinkInput) (R : Res) (g : Clif.Function) (a : Art) : List String :=
  let P := progOf R
  let S := fun n => I.syms.lookup n
  let line (what : String) (info : CallInfo) (h : Clif.Function) : Option String :=
    let vc := (artOf R h).vc
    let results := info.defs.take h.sig.returns.length
    if ReturnPinCheck.check results h vc then none
    else some s!"{what} {h.name}: the call's result definitions {reprStr (results.map (·.1))} (of {info.defs.length} def(s)) are not the callee's return pins {reprStr (ReturnPinCheck.pins h vc)} ({h.sig.returns.length} declared return(s), {if SemanticNI.check h vc then "ordinary" else "Stock ABI"} return mode)"
  a.vcp.blocks.toList.flatMap fun vb => vb.insts.toList.flatMap fun i => match i with
    | .call info | .tryCall info _ => (match info.dest with
      | .sym n => ((P.func? n).bind (line "bl" info)).toList
      | .reg (.vreg t .int) => P.funcs.filterMap fun h =>
        if indToB S g h && (E2E.gotOf a.vcp t).all (· == h.name) &&
            (regLocs h.sig).length == info.uses.length then line "blr, may enter" info h
        else none
      | _ => [])
    | _ => []

/-- A checker `link-check` may decide the program in (#1164): its results, their per-function
checks that do not depend on the rest of the program (`staticChks…`: the validators), and the
lowering the typed Stock proof files name. -/
structure Cand where
  checker : FVTest.E2E.BinVerdict.Checker
  R0 : Res
  stat : List (String × List (String × Bool))
  lowerName : String

/-- The functions of `R` named in `gone` and, transitively, their callers in `R`. -/
partial def callerClosure (R : Res) (gone : Std.HashSet String) : Std.HashSet String :=
  let callers := R.filter fun e => !gone.contains e.1.name &&
    e.1.externs.any fun x => gone.contains x.2.name
  if callers.isEmpty then gone
  else callerClosure R (callers.foldl (fun s e => s.insert e.1.name) gone)

/-- An upper bound of the size of `pruneRun`'s program for these results and checks: the
functions left when only the ones failing the static checks and their callers are dropped. -/
def staticBound (R : Res) (stat : List (String × List (String × Bool))) : Nat :=
  let statM := assocMap stat
  let fails : Std.HashSet String := R.foldl (fun s e =>
    if (bad ((statM[e.1.name]?).getD [])).isEmpty then s else s.insert e.1.name) {}
  let gone := callerClosure R fails
  (R.filter fun e => !gone.contains e.1.name).length

/-- What `pruneRun` decided: the program left (`keep`), the functions dropped with their failing
checks, the failures of the last round (`d`, empty but for program-level checks with `--prune`)
and its input; `d1`/`I1`: the first round's (the whole program, as without `--prune`). -/
structure PruneRun where
  keep : Res
  dropped : List (String × List String)
  d : List (String × List String)
  I : LinkInput
  d1 : List (String × List String)
  I1 : LinkInput

/-- The checks of the checker `c` on its results, all of them (`staticChks…` from `c.stat`, the
link checks, the global checks), with `--prune` (`prune`) repeated after dropping the failing
functions and their callers until none fails. `hoist` (#1119): the functions validated only by
the hoisting mode, with the copy of their unoptimised dump it compared (`Link.hoistCopy`), whose
global values must resolve at each round's symbol table. -/
def pruneRun (I0 : LinkInput) (dataSyms : List String) (c : Cand) (prune : Bool)
    (hoist : Std.HashMap String Clif.Function) : IO PruneRun := do
  let typed := c.checker != .integer
  let typedS := c.checker == .typedStock
  let typedSI := c.checker == .typedStockI
  let mut keep := c.R0
  let mut dropped : List (String × List String) := []
  let mut d : List (String × List String) := []
  let mut first : Option (List (String × List String) × LinkInput) := none
  let mut I := I0
  -- hash maps instead of list scans per element (T3d: a 28k-function program); the checks are
  -- `globalChks`/`linkChks` evaluated through `LinkCtx.of` (`globalChksWith_of`, `linkChksWith_of`)
  let addrs0 := assocMap I0.addrs
  let statM := assocMap c.stat
  repeat
    let keepSet : Std.HashSet String := keep.foldl (fun s e => s.insert e.1.name) {}
    let names := Front.dedupFirst ((keep.flatMap fun e => addrNames e.1) ++
      dataSyms.filter keepSet.contains)
    let syms := names.filterMap fun n => addrs0[n]?.map (n, ·)
    let D := (keep.map fun e => frameDrop (getOk e.2).af).foldl max 0
    I := { I0 with syms, D }
    -- #1119: a function validated only by the hoisting mode needs its copy's global values to
    -- resolve at this round's symbol table (`Link.midPairSymsB`; else it is dropped with its
    -- callers, as any failing function)
    let symsM := assocMap syms
    let hoistChk := fun (g : Clif.Function) => match hoist[g.name]? with
      | some cp => [("Opt.MidVal.globalsResolve (the hoisting mode's copy of the unoptimised function, at the image's symbol table)",
          Opt.MidVal.globalsResolve cp (fun n => symsM[n]?))]
      | none => []
    let P := progOf keep
    let T := tabOf keep
    let C := LinkCtx.of I P T
    -- the program's scans per call site indexed (#1062: `linkChksWithI_of`, `linkChksWithTI_of`,
    -- `linkChksWithTSXR_of`)
    let X := LinkIdx.of P C.ents
    let SI := if typedS || typedSI then sigIdx P C.S else {}
    let returnPins := ReturnPinCtx.of I keep
    -- the return-pin sites tested against the entries they may enter, indexed by GOT name and
    -- parameter types (`returnPinsIdx_eq`: the same value as `returnPinsWith`, #1108; ruint:
    -- every `blr` site against all 227,551 entries, hours on 64 cores)
    let returnPinsY := ReturnPinIdx.of returnPins
    let gl := bad (globalChksWith C I P T)
    -- typed: `chksWithT`'s call-site checks (`linkChksT`: a `blr` that enters no function of the
    -- program may have float uses/defs, `linkChksWithT_of`) and `calleeInt` with `C`'s declared
    -- names and indirect-call flag (`calleeWithB_eq`); typed Stock (`okRWithTSR`, #742, #753):
    -- the class-aware call-site checks with a `blr` site checked for its shape and the return
    -- classes `linkChksWithTSXR` (`linkChksWithTSXR_of`), no `calleeInt`; typed Stock over the
    -- invoked externs (`okRWithTSRI`, #1086): `linkChksWithTSXRI` (`linkChksWithTSXRI_of`)
    let tyChk := fun (g : Clif.Function) => if typed && !typedS && !typedSI then
        [("calleeInt", !calleeWithB (fun n => C.callees.contains n) C.anyInd C.S g || g.sig.returns.all (·.ty.isInt))]
      else []
    let lc := fun (e : Clif.Function × Except String Art) =>
      if typedSI then linkChksWithTSXRI C X SI e.1 e.2
      else if typedS then linkChksWithTSXR C X SI e.1 e.2
      else if typed then linkChksWithTI C X P e.1 e.2 else linkChksWithI C X P e.1 e.2 ++ [("returnPins", returnPinsIdx returnPins returnPinsY e.1)]
    let fs := (keep.zip (Link.parMap (fun e => bad ((statM[e.1.name]?).getD [] ++ lc e ++ tyChk e.1 ++ hoistChk e.1)) keep)).filterMap fun (e, b) =>
      match b with
      | [] => none
      | b => some (e.1.name, b ++ (match e.2 with | .error m => [m] | .ok _ => []))
    d := (if gl.isEmpty then [] else [("(program)", gl)]) ++ fs
    if first.isNone then first := some (d, I)
    let fails := d.filter (·.1 != "(program)")
    if !prune || fails.isEmpty then break
    dropped := dropped ++ fails
    -- and their callers in the program, so that what is left is closed under calls (no function
    -- of the crate becomes an extern of the base environment)
    let mut gone : Std.HashSet String := fails.foldl (fun s b => s.insert b.1) {}
    repeat
      let callers := keep.filter fun e => !gone.contains e.1.name &&
        e.1.externs.any fun x => gone.contains x.2.name
      if callers.isEmpty then break
      dropped := dropped ++ callers.map fun e => (e.1.name, ["(calls a dropped function)"])
      gone := callers.foldl (fun s e => s.insert e.1.name) gone
    keep := keep.filter fun e => !gone.contains e.1.name
  let (d1, I1) := first.getD (d, I)
  return { keep, dropped, d, I, d1, I1 }

def main (args : List String) : IO UInt32 := do
  let some o := parseOpts args none | do IO.eprintln usage; return 2
  let dir : System.FilePath := o.dir
  let (b, exe) ← try Front.readBundle dir []
    catch e => do IO.eprintln s!"link-check: {e}"; return 2
  IO.println s!"link-check: {exe}"
  let A ← match Front.assemble b with
    | .ok A => pure A
    | .error e => do IO.eprintln s!"link-check: {exe}: {e}"; return 1
  -- Reconstruct the input used by lean-backend before the i128 and constant-phi passes.
  -- The binary verifier below proves its claims about the resulting legalized program;
  -- lean-link's separate source theorem composes the original bundle through retyping.
  let retypeVec := o.deadCleanup && A.funcs.any (fun fi => Opt.Retype.useVec128 fi.src)
  let fs ← if !retypeVec then pure A.funcs else
    match A.funcs.mapM Link.retypeInput with
    | .ok fs => pure fs
    | .error e => do IO.eprintln s!"link-check: {exe}: {e}"; return 1
  let fis := (fs.map FnInput.cp).toArray
  -- #1119 (`cargo fv --midval`): the functions compiled from Cranelift's optimised dumps carry
  -- their unoptimised dumps (`src_dump`); the program the theorem is about is the bundle's with
  -- those (`src0`: name → the function link-check's theorem is about without --midval, as `fis`
  -- from the source dumps). Each pair is re-decided here (`Link.midPairB`), nothing cargo fv or
  -- lean-backend said is trusted; a failing pair fails that function's checks (`--prune` drops
  -- it and its callers), and the theorem is named through the validator (`_mid`) only when
  -- `Link.midValidatedB` holds on the (pruned) program. A pair `midPairB` rejects but the
  -- hoisting mode accepts (`Link.hoistCopy`: Cranelift hoisted a `symbol_value` out of a loop)
  -- passes when its copy's global values resolve at the image's symbol table (`pruneRun`'s
  -- `hoist`), and then the theorem is the `_midS` one, whose premise `Link.midValidatedSymsB`
  -- at that table decides.
  let b0 ← try Front.readSrcBundle dir
    catch e => do IO.eprintln s!"link-check: {exe}: {e}"; return 1
  if retypeVec && b0.isSome then
    IO.eprintln s!"link-check: {exe}: vector retyping requires the original dumps, not src_dump pairs"
    return 1
  if retypeVec then
    IO.println "  binary checks use the legalized program after checked vector retyping"
  let src0 : Option (Std.HashMap String Clif.Function) ← match b0 with
    | none => pure none
    | some (b0, _) => match Front.assemble b0 with
      | .ok A0 => pure (some ((A0.funcs.map FnInput.cp).foldl (fun m fi => m.insert fi.func.name fi.func) {}))
      | .error e => do IO.eprintln s!"link-check: {exe}: the source dumps (src_dump): {e}"; return 1
  let nSrc := (b0.map (·.2.length)).getD 0
  if src0.isSome && (o.lean.isSome || o.inputOnly.isSome) then
    IO.eprintln s!"link-check: {exe}: --lean / --input-only: not for a bundle with functions compiled from optimised dumps (#1119)"
    return 1
  let midRes : List (String × Bool × Option Clif.Function) := match src0 with
    | none => []
    | some m => Link.parMap (fun (fi : FnInput) =>
        (fi.func.name, match m[fi.func.name]? with
          | some f0 => if Link.midPairB f0 fi.func then (true, none) else (false, Link.hoistCopy f0 fi.func)
          | none => (false, none))) fis.toList
  let midStat : Std.HashMap String Bool :=
    midRes.foldl (fun s p => s.insert p.1 (p.2.1 || p.2.2.isSome)) {}
  let hoistM : Std.HashMap String Clif.Function :=
    midRes.foldl (fun s p => match p.2.2 with | some c => s.insert p.1 c | none => s) {}
  -- the executable and the data objects the functions reach (renamed to the linked symbols)
  let file ← IO.FS.readBinFile exe
  let dataLines : List String := A.data.map Clif.dataObject
  let addrs := Front.linkAddrs b A
  -- names whose address is in a data object the program reaches (vtable methods)
  let dataSyms : List String := A.data.flatMap (·.refs)
  let I0 : LinkInput := { funcs := fis.toList, addrs, syms := [], raStar := 8, D := 0 }
  -- Other supported compiler modes and whole-file retries can retain earlier
  -- artifacts. Recover their routing from actual bytes, then validate every
  -- selected artifact normally. These are data choices, not source assumptions.
  -- One task per function (`Link.parMap`, T3d: up to five pipelines per function).
  let choices : List (String × Nat) := match phdrs (fileRd file) with
    | none => []
    | some phs =>
      let rd := fileRd file
      let route (fi : FnInput) : Option (String × Nat) :=
        let f := fi.func
        if (Stock.MemorySretCopy.eligible f || (Stock.VoidCall.sourceData? f).isSome || Stock.Arithmetic.eligible f || Stock.Mixed.activationEligible f ||
            Stock.Logical.activationEligible f || Stock.Scalar.activationEligible f || (((((((Stock.MemorySinkExt.eligible f || Stock.MemoryCapturedCopy.eligible f || Stock.MemoryLoadStore.eligible f) || Stock.MemoryStoreCfg.eligible f) || Stock.MemoryStore.eligible f) || Stock.MemoryExtending.eligible f) || Stock.MemoryUnsigned.eligible f || Stock.MemoryCfg.eligible f || Stock.Memory.eligible f || Stock.ParameterCfg.leafEligible f || Stock.ConditionalForwardCfg.leafEligible f) || Stock.ConditionalCfg.leafEligible f) || Stock.ForwardCfg.leafEligible f || Stock.LinearCfg.eligible f || Stock.TwoBlock.Entry.eligible f)) &&
            !(Stock.D0.eligible f || Stock.ScalarAdd.activationEligible f) then
          -- Probe each complete route before its transactional retry. A retained
          -- logical/mixed artifact must not be skipped directly to legacy.
          let routes := Stock.VoidCall.NI.lowerRoutes.zipIdx
          let probes := if Stock.MemorySretCopy.eligible f || (Stock.VoidCall.sourceData? f).isSome then
              routes.drop 22 ++ routes.take 22
            else routes
          let found := probes.find? fun (lower, _) =>
            match I0.pipeOfWithLowering lower (productionStage o.deadCleanup) fi with
            | .error _ => false
            | .ok a => (checkAlloc a.vcp a.rf).toBool &&
                Backend.Proof.Driver.prepCheck (productionStage o.deadCleanup f a.vc) a.vcp &&
                (SemanticABI.checkCalls f a.vc || lowerOkTSB f a.vc) && artB I0 rd phs a
          let idx := (found.map (·.2)).getD 4
          if idx != 0 || Stock.MemorySretCopy.eligible f || (Stock.VoidCall.sourceData? f).isSome || (((((((Stock.MemorySinkExt.eligible f || Stock.MemoryCapturedCopy.eligible f || Stock.MemoryLoadStore.eligible f) || Stock.MemoryStoreCfg.eligible f) || Stock.MemoryStore.eligible f) || Stock.MemoryExtending.eligible f) || Stock.MemoryUnsigned.eligible f || Stock.MemoryCfg.eligible f || Stock.Memory.eligible f || Stock.ParameterCfg.leafEligible f || Stock.ConditionalForwardCfg.leafEligible f) || Stock.ConditionalCfg.leafEligible f) || Stock.ForwardCfg.leafEligible f || Stock.LinearCfg.eligible f || Stock.TwoBlock.Entry.eligible f) then some (f.name, idx) else none
        else none
      (Link.parMap route I0.funcs).filterMap id
  let actualLower := Stock.VoidCall.NI.lowerWithRoutes choices
  let lowerNameOf (cs : List (String × Nat)) : String :=
    "(Backend.Stock.VoidCall.NI.lowerWithRoutes [" ++
      ", ".intercalate (cs.map fun (name,idx) => "(" ++ leanStr name ++ ", " ++ toString idx ++ ")") ++ "])"
  let lowerName := lowerNameOf choices
  if o.profile then
    -- the slowest functions: the pipeline, the lowering validator, the allocation checker
    let mut tot : Array (Nat × String × Nat × Nat × Nat) := #[]
    for fi in fis do
      let t0 ← IO.monoMsNow
      let f := fi.func
      let r := I0.pipeProductionWith actualLower o.deadCleanup fi
      let ok := r.toBool
      let t1 ← IO.monoMsNow
      let a := getOk r
      let lc := Backend.SemanticABI.checkCalls f a.vc
      let t2 ← IO.monoMsNow
      let ca := (checkAlloc a.vcp a.rf).toBool
      let t3 ← IO.monoMsNow
      if !(ok && lc && ca) then IO.println s!"  profile: {f.name} fails the pipeline or a validator"
      tot := tot.push (t3 - t0, f.name, t1 - t0, t2 - t1, t3 - t2)
    for (t, n, a, b, c) in (tot.qsort (fun x y => x.1 > y.1)).toList.take 10 do
      IO.println s!"  profile: {t} ms {n} (pipeline {a}, lowerCheck {b}, checkAlloc {c})"
    IO.println s!"  profile: {(tot.map (·.1)).foldl (· + ·) 0} ms in total"
  let t0 ← IO.monoMsNow
  -- `I0.resultsProductionWith actualLower o.deadCleanup`, one task per function (`Link.parMap_eq`)
  let R0I : Res := Link.parMap (fun fi => (fi.func, I0.pipeProductionWith actualLower o.deadCleanup fi)) I0.funcs
  -- the CLIF image's symbols and the call-level stack
  -- the checks that do not depend on the rest of the program, once (`staticChks`: the
  -- validators); then `diagR` with them (`chks = staticChks ++ linkChks`)
  let D0 := (R0I.map fun e => frameDrop (getOk e.2).af).foldl max 0
  -- `staticChksSemanticNI` once per function: the integer checks `statI` from it
  -- (`semanticForOfNI_eq`), the typed Stock checks `statS0` below too (`withTSOfNI_eq`)
  let statNI := Link.parMap (fun e => staticChksSemanticNI (productionStage o.deadCleanup) { I0 with D := D0 } e.1 e.2) R0I
  let statI := (R0I.zip statNI).map fun (e, ni) => (e.1.name, semanticForOfNI returnPinCallsExtra e.1 e.2 ni)
  let failI := statI.filterMap fun e => if (bad e.2).isEmpty then none else some e.1
  -- #1119: the mid-end validator's pair is one more check of each function
  let midChk := "Link.midPairB or Link.hoistCopy (the compiled function validated against the unoptimised one; the hoisting mode's copy checked at the image's symbol table below)"
  let withMid := fun (c : Cand) => if src0.isNone then c else
    { c with stat := c.stat.map fun (n, cs) => (n, cs ++ [(midChk, midStat.getD n false)]) }
  let cI : Cand := withMid ⟨.integer, R0I, statI, lowerName⟩
  -- #753 R4: where the integer validators accept every function, the integer checker is decided
  -- first (`pruneRun`, reused below); when one of its checks fails (a link check such as
  -- `callRegs/blrRegs`: since #753 the compiler's typed checks `okRWithTSR` check a `blr` site for
  -- its shape only, so `Link.TypedCompilerWith.attempt` may write an executable the integer checker
  -- rejects), the typed Stock checker below is a candidate too. This only chooses among checkers
  -- that each decide their theorem's premises (#1164).
  let runI : Option PruneRun ← if failI.isEmpty then some <$> pruneRun I0 dataSyms cI o.prune hoistM
    else pure none
  let failLinkI := (runI.map (·.d1)).getD []
  -- the typed checks on the Stock route's results (#722, `Link.SemanticCompilerWith.attemptT`'s
  -- output, typed `--verified` when the units hold Stock code): the results `R0I` with
  -- `staticChksWithTSR` (the checker `okRWithTSR`, #753: the Stock validator on an integer function
  -- without call sites or the retained production check, the typed validators on
  -- `lowerFunction`'s output; a `blr` site checked for its shape); a candidate checker (#1164,
  -- below) when integer validators reject functions or, #753, the integer checker fails otherwise
  -- (`failLinkI`), and the executable holds `R0I`'s code wherever it is not `lowerFunction`'s;
  -- theorem `E2E.SemanticExecBytes.binary_correct_exec_provenTSR`.
  -- #1040: the route recovery above takes the ABI-aware Stock routes first, so where one of them
  -- gives the same bytes as the route the compiler's typed route `attemptT` took (an `sret` copy:
  -- the Stock sret-copy route and `lowerFunction` emit the same code), the recovered artifact is
  -- the Stock one, which `lowerOkTSRB` rejects. Such a function takes, for the typed checker, the
  -- first route in the compiler's order with the same bytes that passes `lowerOkTSRB`
  -- (`typedRoute?`); the proof files then name that route list.
  let stockTS : Option (Res × String × List (String × List (String × Bool)) × Nat × Nat × Bool) :=
    if !failI.isEmpty || !failLinkI.isEmpty then
      let failSet : Std.HashSet String := failI.foldl (·.insert ·) {}
      let statS0 := Link.parMap (fun (p : (Clif.Function × Except String Art) × List (String × Bool)) =>
        (p.1.1.name, withTSROfNI p.1.1 p.1.2 p.2)) (R0I.zip statNI)
      let choiceM : Std.HashMap String Nat := choices.foldl (fun m p => m.insert p.1 p.2) {}
      let reroute : List (String × Nat) := match phdrs (fileRd file) with
        | none => []
        | some phs => (Link.parMap (fun (p : FnInput × String × List (String × Bool)) =>
            match choiceM[p.2.1]? with
            | some i => if (bad p.2.2).isEmpty then none else
                match typedRoute? I0 o.deadCleanup (artB I0 (fileRd file) phs) p.1 with
                | some j => if j != i then some (p.2.1, j) else none
                | none => none
            | none => none) (I0.funcs.zip statS0)).filterMap id
      let rerouteM : Std.HashMap String Nat := reroute.foldl (fun m p => m.insert p.1 p.2) {}
      let choicesS := choices.map fun (n, i) => (n, (rerouteM[n]?).getD i)
      let lowerS := Stock.VoidCall.NI.lowerWithRoutes choicesS
      let R0S : Res := if reroute.isEmpty then R0I else
        Link.parMap (fun (p : FnInput × Clif.Function × Except String Art) =>
          if rerouteM.contains p.2.1.name then (p.2.1, I0.pipeProductionWith lowerS o.deadCleanup p.1)
          else p.2) (I0.funcs.zip R0I)
      let D0S := (R0S.map fun e => frameDrop (getOk e.2).af).foldl max 0
      let statS := if reroute.isEmpty then statS0 else
        Link.parMap (fun (p : (String × List (String × Bool)) × Clif.Function × Except String Art) =>
          if D0S != D0 || rerouteM.contains p.1.1 then
            (p.1.1, staticChksWithTSR (productionStage o.deadCleanup) { I0 with D := D0S } p.2.1 p.2.2)
          else p.1) (statS0.zip R0S)
      let fixedS := (statS.filter fun e => failSet.contains e.1 && (bad e.2).isEmpty).length
      let bytesS := match phdrs (fileRd file) with
        | none => false
        | some phs => (Link.parMap (fun e => match e.2 with
            | .ok a => artB I0 (fileRd file) phs a || lowersToB e.1 a.vc
            | .error _ => true) R0S).all id
      some (R0S, lowerNameOf choicesS, statS, reroute.length, fixedS, bytesS)
    else none
  -- the typed checker (S11e6, #615): when integer validators reject functions, the cleanup
  -- results `I.resultsCleanup` with the typed checks `chksWithT cleanupStage` (the checker
  -- `okBCleanupT`, which accepts integer functions too: `Link.DeadCleanup.compileExeT`'s output,
  -- typed `--verified`); a candidate checker (#1164, below) when the typed validators accept some
  -- of the rejected functions; theorem `E2E.DeadCleanupExecBytes.binary_correct_exec_provenT`.
  -- `okBCleanupT`'s static checks of one function on its cleanup result (their "depth" check holds
  -- at every `D` at least the function's own frame, so this is its entry in the candidate's checks)
  let typedOk := fun (fi : FnInput) =>
    let r := I0.pipeCleanupOf fi
    (bad (staticChksWithT cleanupStage { I0 with D := max D0 (frameDrop (getOk r).af) }
      fi.func r)).isEmpty
  -- the candidate's results are computed only when it is run; its bound: the functions left when
  -- the integer-rejected ones it rejects too and their callers are dropped
  let (lazyT, noteT) : Option (Nat × Thunk Cand) × String :=
    if o.deadCleanup && !failI.isEmpty then
      let failSet : Std.HashSet String := failI.foldl (·.insert ·) {}
      let probe := Link.parMap (fun (fi : FnInput) => (fi.func.name, typedOk fi))
        (I0.funcs.filter fun fi => failSet.contains fi.func.name)
      let fixed := (probe.filter (·.2)).length
      if fixed > 0 then
        let gone := callerClosure R0I (probe.foldl (fun s p => if p.2 then s else s.insert p.1) {})
        (some ((R0I.filter fun e => !gone.contains e.1.name).length, Thunk.mk fun _ =>
          let R0T : Res := Link.parMap (fun fi => (fi.func, I0.pipeCleanupOf fi)) I0.funcs
          let DT := (R0T.map fun e => frameDrop (getOk e.2).af).foldl max 0
          withMid ⟨.typed, R0T, Link.parMap (fun e => (e.1.name, staticChksWithT cleanupStage { I0 with D := DT } e.1 e.2)) R0T, lowerName⟩),
          s!"  typed checks: {fixed} of the {failI.length} function(s) failing the integer validators pass the typed ones (okBCleanupT's)")
      else (none, s!"  typed checks: none of the {failI.length} function(s) failing the integer validators pass the typed ones (okBCleanupT's)")
    else (none, "")
  let (candS, noteS) : Option Cand × String := match stockTS with
    | some (R0S, nameS, statS, nRe, fixedS, bytesS) =>
      (if bytesS then some (withMid ⟨.typedStock, R0S, statS, nameS⟩) else none,
        s!"  typed checks: {if failI.isEmpty then s!"the integer checker fails for {failLinkI.length} function(s) or the program (#753); the typed Stock checker on the Stock route's results (okRWithTSR's) is a candidate" else s!"{fixedS} of the {failI.length} function(s) failing the integer validators pass the typed ones on the Stock route's results (okRWithTSR's)"}{if nRe == 0 then "" else s!", {nRe} function(s) on the typed route with the same bytes (#1040)"}{if bytesS then "" else "; the executable does not hold those results' code (artB), so this checker is not a candidate"}")
    | none => (none, "")
  -- #1086: the typed Stock checker over the invoked externs (`okRWithTSRI`) on the same results,
  -- its static checks `staticChksWithTSR`'s with the indirect-call signatures as the typed scope
  -- asks (`withTSRIOfTSR`, `staticChksWithTSRI_eq_set`); a candidate after `okRWithTSR`'s, so it
  -- is chosen only where it keeps more functions (theorem `…_provenTSRI`)
  let candSI : Option Cand := match stockTS with
    | some (R0S, nameS, statS, _, _, true) =>
      some (withMid ⟨.typedStockI, R0S,
        (statS.zip R0S).map fun ((n, l), e) => (n, withTSRIOfTSR e.1 l), nameS⟩)
    | _ => none
  if src0.isSome then
    IO.println s!"  mid-end validator: {nSrc} function(s) compiled from Cranelift's optimised dumps (src_dump: the unoptimised one); the pair fails for {(midStat.toList.filter (!·.2)).length} (Link.midPairB and the hoisting mode's Link.hoistCopy reject it); Link.hoistCopy accepts {hoistM.size} that Link.midPairB rejects (their copy's global values checked at the image's symbol table)"
  for n in [noteS, noteT] do
    if !n.isEmpty then IO.println n
  -- #1164: the checker is the candidate whose `--prune` program is the largest (ties: typed Stock
  -- `okRWithTSR`, typed Stock `okRWithTSRI`, typed, integer), each candidate decided completely
  -- by `pruneRun`. One binary theorem is about one checker's results, so the program is checked
  -- by one checker; this only chooses which. A candidate whose validators alone leave fewer
  -- functions (`staticBound`, or the typed probe's bound) than the best found cannot win and is
  -- not run.
  let entries : List (FVTest.E2E.BinVerdict.Checker × Option Nat × Thunk Cand) :=
    (candS.map fun c => (c.checker, none, Thunk.pure c)).toList ++
      (candSI.map fun c => (c.checker, none, Thunk.pure c)).toList ++
      (lazyT.map fun (b, t) => (.typed, some b, t)).toList ++ [(.integer, none, Thunk.pure cI)]
  let nF := I0.funcs.length
  IO.println s!"  static checks done in {(← IO.monoMsNow) - t0} ms"
  let (cand, run) ← match entries with
    | [(_, _, t)] => do pure (t.get, ← match runI with
        | some r => pure r
        | none => pruneRun I0 dataSyms t.get o.prune hoistM)
    | _ => do
      IO.println s!"  checker candidates (#1164: the one whose --prune program is the largest; ties: typed Stock (okRWithTSR), typed Stock (okRWithTSRI), typed, integer):"
      let ranked := (entries.zipIdx.map fun ((ch, b, t), i) =>
          ((b.getD (staticBound t.get.R0 t.get.stat)), i, ch, b, t)).mergeSort
        fun x y => x.1 > y.1 || (x.1 == y.1 && x.2.1 ≤ y.2.1)
      let mut best : Option (Nat × Nat × Cand × PruneRun) := none
      for (b, i, ch, b0, t) in ranked do
        let skip := match best with
          | some (k, j, _, _) => b < k || (b == k && i > j)
          | none => false
        if skip then
          IO.println s!"    {ch.label}: not run (its validators leave at most {b} of {nF} functions)"
          continue
        let c := t.get
        -- the typed candidate's bound was its probe's; with its results, its validators' own
        let b' := if b0.isSome then staticBound c.R0 c.stat else b
        let skip' := match best with
          | some (k, j, _, _) => b' < k || (b' == k && i > j)
          | none => false
        if skip' then
          IO.println s!"    {ch.label}: not run (its validators leave at most {b'} of {nF} functions)"
          continue
        -- the integer checker's run above (`runI`) when it was the `--prune` one
        let run ← match ch, runI with
          | .integer, some r => if o.prune then pure r else pruneRun I0 dataSyms c true hoistM
          | _, _ => pruneRun I0 dataSyms c true hoistM
        IO.println s!"    {ch.label}: {run.keep.length} of {nF} functions pass ({(c.stat.filter fun e => !(bad e.2).isEmpty).length} fail the validators)"
        let better := match best with
          | some (k, j, _, _) => run.keep.length > k || (run.keep.length == k && i < j)
          | none => true
        if better then best := some (run.keep.length, i, c, run)
      match best with
      | some (_, _, c, run) => pure (c, run)
      | none => do pure (cI, ← pruneRun I0 dataSyms cI o.prune hoistM)
  let typed := cand.checker != .integer
  let typedS := cand.checker == .typedStock || cand.checker == .typedStockI
  let R0 := cand.R0
  let lowerNameS := cand.lowerName
  let nStat := (cand.stat.filter fun e => !(bad e.2).isEmpty).length
  IO.println s!"  checker: {cand.checker.label}"
  IO.println s!"  static checks (the validators): {nStat} function(s) fail"
  -- what a per-function mix of the checkers would add (none is proven: one binary theorem is
  -- about one checker's results): the other candidates' validators on the chosen one's rejections
  if entries.length > 1 then
    let failC := cand.stat.filterMap fun e => if (bad e.2).isEmpty then none else some e.1
    if !failC.isEmpty then
      let fs : Std.HashSet String := failC.foldl (·.insert ·) {}
      let others := (entries.filter (·.1 != cand.checker)).map fun (ch, _, t) =>
        let k := if ch == .typed then
            (Link.parMap (fun fi => typedOk fi && (src0.isNone || midStat.getD fi.func.name false))
              (I0.funcs.filter fun fi => fs.contains fi.func.name)).countP id
          else (t.get.stat.filter fun e => fs.contains e.1 && (bad e.2).isEmpty).length
        s!"the {ch.label} ones accept {k}"
      IO.println s!"  of the {failC.length} function(s) the chosen checker's validators reject, {", ".intercalate others}"
  -- without `--prune`, the first round: the failures on the whole program
  let (keep, dropped, d, I) := if o.prune then (run.keep, run.dropped, run.d, run.I)
    else (R0, [], run.d1, run.I1)
  let ms := (← IO.monoMsNow) - t0
  -- report
  IO.println s!"  {R0.length} functions, {I0.addrs.length} link-map addresses, {I.syms.length} CLIF image symbols, D = {I.D}; checked in {ms} ms"
  let failing := if o.prune then dropped ++ d else d
  let P0 := progOf R0
  for (n, bs) in failing do
    IO.println s!"  FAIL {n}:"
    for b in bs do
      IO.println s!"      {b}"
      if let some e := R0.find? (·.1.name == n) then
        for l in detail I P0 e.1 (getOk e.2) b do IO.println s!"        {l}"
        if b == "returnPins" then
          for l in returnPinDetail I R0 e.1 (getOk e.2) do IO.println s!"        {l}"
  let mut counts : Std.HashMap String Nat := {}
  for (_, bs) in failing do
    for b in bs.eraseDups do counts := counts.insert b (counts.getD b 0 + 1)
  if !counts.isEmpty then
    IO.println "  failing premises (functions):"
    for (b, c) in counts.toList.mergeSort (fun a b => a.2 ≥ b.2) do
      IO.println s!"    {c}  {b}"
  if o.prune then
    IO.println s!"  --prune: {keep.length} of {R0.length} functions pass ({dropped.length} dropped)"
  let ok := d.isEmpty
  IO.println (if ok then "  okB: true" else "  okB: false")
  -- the (pruned) program
  let keepNames := keep.map (·.1.name)
  let keepSet : Std.HashSet String := keepNames.foldl (·.insert ·) {}
  let funcs := (I0.funcs.zip (R0.map (·.1.name))).filter (keepSet.contains ·.2)
  let kAliases := I.aliases.filter fun p => keepSet.contains p.1
  let aliases0 : Std.HashSet String := I0.aliases.foldl (fun s p => s.insert p.1) {}
  let kAliasSet : Std.HashSet String := kAliases.foldl (fun s p => s.insert p.1) {}
  let kAddrs := I.addrs.filter fun p => !aliases0.contains p.1 || kAliasSet.contains p.1
  let I' : LinkInput := { I with funcs := funcs.map (·.1), aliases := kAliases, addrs := kAddrs }
  -- `--input-only`: the input alone (no Lean proof), whatever the checks say
  if let some out := o.inputOnly then
    -- drop the functions outside `InScopeP`'s per-function conditions and, transitively, their
    -- callers (as `--prune`), so that the rest is in scope
    let mut I' := I'
    let mut outScope : List String := []
    repeat
      let P := I'.prog
      let S := fun n => I'.syms.lookup n
      let bad := P.funcs.filter fun g => !(fnScopeB g && declSigB P g && indB P S g &&
        callScopeB P S g && outScopeB P g)
      if bad.isEmpty then break
      let mut gone : Std.HashSet String := bad.foldl (fun s g => s.insert g.name) {}
      repeat
        let callers := P.funcs.filter fun g => !gone.contains g.name &&
          g.externs.any fun x => gone.contains x.2.name
        if callers.isEmpty then break
        gone := callers.foldl (fun s g => s.insert g.name) gone
      outScope := outScope ++ gone.toList
      I' := { I' with funcs := I'.funcs.filter fun fi => !gone.contains fi.func.name }
    if !outScope.isEmpty then
      IO.println s!"  --input-only: dropped {outScope.length} function(s) outside InScopeP (and their callers): {outScope}"
    let nSl := max ((I'.funcs.length + sliceSize - 1) / sliceSize) 1
    let pairs (l : List (String × Nat)) := ",\n    ".intercalate (l.map fun p => s!"({leanStr p.1}, {p.2})")
    let mut t := s!"import FV.E2E.LinkCheck\n\n/-! The input of `{exe}` (generated by `link-check --input-only`). -/\n\nnamespace Crates.{o.module}\n\nopen E2E E2E.LinkCheck\n\n"
    for (fi, i) in I'.funcs.zipIdx do
      let indices := (if fi.k == 0 then "" else s!"\n  k := {fi.k}") ++
        (if fi.j == 0 then "" else s!"\n  j := {fi.j}")
      t := t ++ s!"/-- `{fi.func.name}` -/\ndef fn{i} : FnInput where\n  clif := {leanStr fi.clif}\n  ra := {leanStr fi.ra}{indices}\n\n"
    for k in List.range nSl do
      let fns := ", ".intercalate (((List.range I'.funcs.length).drop (k * sliceSize)).take sliceSize |>.map (s!"fn{·}"))
      t := t ++ s!"/-- Slice {k} of the functions. -/\ndef slice{k} : List FnInput := [{fns}]\n\n"
    let aliases := if I'.aliases.isEmpty then "" else
      "\n  aliases := [" ++ ", ".intercalate (I'.aliases.map fun p => s!"({leanStr p.1}, {leanStr p.2})") ++ "]"
    t := t ++ s!"/-- The crate's input. -/\ndef input : LinkInput where\n  funcs := {" ++ ".intercalate ((List.range nSl).map (s!"slice{·}"))}\n  addrs := [\n    {pairs I'.addrs}]\n  syms := [\n    {pairs I'.syms}]\n  raStar := {I'.raStar}\n  D := {I'.D}{aliases}\n\nend Crates.{o.module}\n"
    if let some pd := (out : System.FilePath).parent then IO.FS.createDirAll pd
    IO.FS.writeFile out t
    IO.println s!"  wrote {out} ({I'.funcs.length} functions)"
    return 0
  -- the binary checks (`FV/E2E/BinCheck.lean`) on the executable: its code, data objects and
  -- symbols against the program
  let tb ← IO.monoMsNow
  let r := fileRd file
  let phs := (phdrs r).getD []
  let hdrOk := match ehdr r with
    | some e => staticB e phs
    | none => false
  let arts := keep.map fun e => (e.1.name, getOk e.2)
  -- the link map and the aliases in hash maps, built once (`artWithB_assocMap`, `objWithB_assocMap`)
  let addrM := assocMap I'.addrs
  let aliasM := assocMap I'.aliases
  let ad := fun n => (addrM[n]?).getD 0
  let al := fun n => aliasM[n]?
  let mut codeBad := 0
  let mut words := 0
  for (n, a) in arts do
    words := words + a.fb.words.size
    if !artWithB ad al r phs a then
      codeBad := codeBad + 1
      IO.println s!"  BIN code {n}:"
      for m in (artDiag I' r phs a).take 8 do IO.println s!"      {m}"
  -- the forms the linker left the relocated words in
  let mut nBl := 0
  let mut nNopAdr := 0
  let mut nAdrpAdd := 0
  let mut nGot := 0
  let mut nTls := 0
  for (_, a) in arts do
    for rl in a.fb.relocs do
      match rl.type with
      | .call26 => nBl := nBl + 1
      | .adrGotPage | .adrPrelPgHi21 =>
        match wordIn r phs (wAt a rl.offset), wordIn r phs (wAt a (rl.offset + 4)) with
        | some x0, some x1 =>
          if x0 == nopW then nNopAdr := nNopAdr + 1
          else if x1.toNat / 2 ^ 22 == 0x3e5 then nGot := nGot + 1
          else nAdrpAdd := nAdrpAdd + 1
        | _, _ => pure ()
      | .tlsDescAdrPage21 => nTls := nTls + 1
      | _ => pure ()
  IO.println s!"  relocations: {nBl} bl, address pairs {nNopAdr} nop+adr, {nAdrpAdd} adrp+add, {nGot} adrp+ldr (GOT), {nTls} TLSDESC sequences"
  -- the data objects the kept functions reach
  let allData := parseData dataLines
  -- the first object of each name (`find?`'s answer)
  let dataM : Std.HashMap String Clif.DataObject :=
    allData.foldl (fun m o => if m.contains o.name then m else m.insert o.name o) {}
  let roots := Front.dedupFirst (keep.flatMap fun e => addrNames e.1)
  let mut reach : Std.HashSet String := roots.foldl (·.insert ·) {}
  let mut todo := roots
  repeat
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if let some o := dataM[n]? then
        for it in o.items do
          if let .addr m _ := it then
            if !reach.contains m then
              reach := reach.insert m
              todo := m :: todo
  let D := allData.filter (reach.contains ·.name)
  let mut dataBad := 0
  for o in D do
    if !objWithB (fun n => addrM[n]?) r phs o then
      dataBad := dataBad + 1
      IO.println s!"  BIN data {o.name}:"
      for m in (objDiag I' r phs o).take 8 do IO.println s!"      {m}"
  -- the symbol table against the link map
  let idx := symIndex file
  let cert : List (String × Nat × Nat) := I'.addrs.filterMap fun p =>
    (idx.get? (symName p.1, p.2)).map (p.1, ·)
  let ex : Excerpt := [(0, file)]
  let certM := assocMap cert
  let symsBad := I'.addrs.filter fun p => !(aliasM[p.1]?).isSome && !(certM[p.1]?).isSome
  for p in symsBad do
    IO.println s!"  BIN symbol {p.1}: no defined symbol {symName p.1} = {hexN p.2} in the executable's symbol table"
  let symsOk := symsWithB (fun n => aliasM[n]?) (fun n => certM[n]?) I' ex
  let binOk := hdrOk && codeBad == 0 && dataBad == 0 && symsOk
  IO.println s!"  binary checks done in {(← IO.monoMsNow) - tb} ms"
  IO.println (if binOk then
      s!"  binary: ok ({arts.length} functions, {words} words, {D.length} data objects, {I'.addrs.length - I'.aliases.length} symbols)"
    else s!"  binary: FAIL code={codeBad} data={dataBad} syms={symsBad.length} hdr={if hdrOk then 0 else 1}")
  -- the code map of the executable machine (`codeMapB`, `FV/E2E/CodeMap.lean`: a premise of the
  -- theorem about the executable's own words, not of `okB`; evaluated as `codeMapLinB`,
  -- `@[csimp] codeMapB_eq_lin`, without comparing every pair of functions, #1109)
  let codeOk := codeMapB I' (tabOf keep)
  IO.println (if codeOk then "  code map: ok" else "  code map: FAIL (codeMapB)")
  -- the GOT slots the program's `adrp`/`ldr` pairs read (`GotOk`, decided on the whole file:
  -- `E2E.SemanticExecBytes.gotTabB_sound`, `E2E.DeadCleanupExecBytes.gotTabB_sound`), #1093
  let tg ← IO.monoMsNow
  let gotOk := E2E.GotTab.gotTabB (tabOf keep) ex
  IO.println s!"  GOT: {if gotOk then "ok" else "FAIL (GotOk)"} ({E2E.GotTab.gotPairs (tabOf keep) ex} GOT pair(s) with an ldr; {(← IO.monoMsNow) - tg} ms)"
  -- the stack bound (`budMap`) of the (pruned) program: a function has a budget iff no call
  -- cycle is reachable from it (`StackBound.budC_isSome_iff`)
  let Pk := progOf keep
  let sk := assocMap I.syms
  let stackM := budMapFast I keep
  let artM := artMap keep
  let stackOf (g : Clif.Function) : Option Nat :=
    (stackM.get? g.name).map (frameDrop ((artM[g.name]?).getD default).af + ·)
  let bad := Pk.funcs.filter fun g => (stackOf g).isNone
  let s := Pk.funcs.foldl (fun x g => max x ((stackOf g).getD 0)) 0
  if bad.isEmpty then
    IO.println s!"  stack: {s} bytes at most (no call cycle)"
  else
    IO.println s!"  stack: recursive: the calls of {bad.length} function(s) reach a call cycle (their stack stays a premise): {(bad.map (·.name)).take 10}{if bad.length > 10 then " …" else ""}; the other {Pk.funcs.length - bad.length}: {s} bytes at most"
  -- the theorem these checks instantiate (#1092): named only when every premise it takes that
  -- is a fact about the program and the file holds (`FVTest.E2E.BinVerdict`)
  let checker : FVTest.E2E.BinVerdict.Checker := cand.checker
  -- #1119: with source dumps, the theorem through the validator (`…_mid`), about the program of
  -- the unoptimised dumps; its premise `Opt.MidVal.ValidatedC P0.funcs (prog I).funcs` decided
  -- here on the (pruned) program (`Link.midValidatedB_sound`). When a function of it is validated
  -- only by the hoisting mode, the `…_midS` theorem: its premise `Opt.FunsSimMUAt (fun n =>
  -- I.syms.lookup n) P0.funcs (prog I).funcs` decided at the image's symbol table
  -- (`Link.midValidatedSymsB_sound`)
  let midS := Pk.funcs.any fun g => hoistM.contains g.name
  let midOk : Bool := match src0 with
    | none => true
    | some m =>
      let P0 := Pk.funcs.map fun g => (m[g.name]?).getD default
      if midS then Link.midValidatedSymsB (fun n => I.syms.lookup n) P0 Pk.funcs
      else Link.midValidatedB P0 Pk.funcs
  if src0.isSome then
    if midS then
      IO.println s!"  mid-end validator: midValidatedSymsB {if midOk then "holds" else "FAILS"} at the image's symbol table on the (pruned) program ({Pk.funcs.length} functions, {(Pk.funcs.filter fun g => hoistM.contains g.name).length} validated by the hoisting mode)"
      IO.println s!"  {FVTest.E2E.BinVerdict.binVerdictMidS checker (!bad.isEmpty) ok binOk codeOk gotOk midOk}"
    else
      IO.println s!"  mid-end validator: midValidatedB {if midOk then "holds" else "FAILS"} on the (pruned) program ({Pk.funcs.length} functions)"
      IO.println s!"  {FVTest.E2E.BinVerdict.binVerdictMid checker (!bad.isEmpty) ok binOk codeOk gotOk midOk}"
  else
    IO.println s!"  {FVTest.E2E.BinVerdict.binVerdict checker (!bad.isEmpty) ok binOk codeOk gotOk}"
  -- no caller: no function declares it, and no indirect call can enter it (`edgeB`)
  let cs := calleeSet Pk
  let iSigs := (Pk.funcs.filter (!indFreeB ·)).flatMap indSigs
  let es := (Pk.funcs.filter fun h => !(cs.contains h.name ||
      ((sk[h.name]?).isSome && iSigs.any fun s => decide (LinkSys.IndSigMatch s h)))).map fun g =>
    (g.name, stackOf g)
  let es := es.mergeSort fun x y => x.2.getD (2 ^ 64) ≥ y.2.getD (2 ^ 64)
  IO.println s!"  stack: {es.length} entries (no caller in the program):"
  for (n, v) in es.take 10 do
    IO.println s!"      {match v with | some v => toString v | none => "recursive"}  {n}"
  if es.length > 10 then IO.println s!"      … {es.length - 10} more"
  -- the Lean file
  if let some out := o.lean then
    if !ok || !binOk then
      IO.eprintln "link-check: the checks fail; no Lean file written"
      return 1
    let entries := o.entries.getD keepNames
    let missing := entries.filter (!keepNames.contains ·)
    if !missing.isEmpty then
      IO.eprintln s!"link-check: entries not in the program: {missing}"
      return 1
    let noTls := keep.all fun e => !Backend.hasTls e.1
    -- the excerpts the binary checks read: the headers; per slice, the functions' code and GOT
    -- slots; the data objects; the symbol entries and names
    let some e := ehdr r | return 1
    let hdr : Excerpt := [(0, file.extract 0 64), (e.phoff, file.extract e.phoff (e.phoff + 56 * e.phnum)),
      (e.shoff, file.extract e.shoff (e.shoff + 64 * e.shnum))]
    let nSl := max ((funcs.length + sliceSize - 1) / sliceSize) 1
    let slices : List Excerpt := (List.range nSl).map fun k =>
      coalesce file (((funcs.drop (k * sliceSize)).take sliceSize).flatMap fun p =>
        let a := (arts.lookup p.2).getD default
        (artRanges r phs a).flatMap fun rg => fileChunks file phs rg.1 rg.2)
    let dataEx : Excerpt := coalesce file (D.flatMap fun o =>
      fileChunks file phs (objAt I' o).toNat (objBytes I' o).length)
    let dLines := dataLines.filter fun l => D.any fun o => parseData [l] == [o]
    let bg : BinGen := ⟨hdr, slices, dataEx, coalesce file (symChunks file cert), cert, dLines⟩
    -- the modules of an earlier split of this crate's proof (`leanFiles`)
    let dir : System.FilePath := out.dropRight ".lean".length
    if ← dir.isDir then
      for e in ← dir.readDir do
        if e.fileName == "Input.lean" || (e.fileName.startsWith "Slice" && e.fileName.endsWith ".lean") then
          IO.FS.removeFile e.path
    let stackGood := entries.filter fun e => match Pk.func? e with
      | some f => (stackOf f).isSome
      | none => false
    let stackAll := Pk.funcs.all fun g => (stackOf g).isSome
    let stackS := if stackAll then some (Pk.funcs.foldl (fun x g => max x ((stackOf g).getD 0)) 0)
      else none
    -- typed Stock: the checker is `okRWithTSR` (#753 R4), so its proofs are the `R` ones (`tsr`);
    -- or `okRWithTSRI` (#1086), the `RI` ones (`tsri`)
    let proofFiles := if typed then
        FVTest.E2E.TypedLinkProofWith.leanFilesTypedWith
          (if typedS then lowerNameS else "Backend.lowerFunction") I' (funcs.map (·.2)) entries out o.module exe o.deadCleanup noTls stackS stackGood bg (lowerImport := "FV.Backend.Lowering.StockVoidCallNI") (tsr := cand.checker == .typedStock) (tsri := cand.checker == .typedStockI)
      else FVTest.E2E.ReturnPinLinkProofWith.leanFilesReturnPinWith lowerName I' (funcs.map (·.2)) entries out o.module exe o.deadCleanup noTls stackS stackGood bg (lowerImport := "FV.Backend.Lowering.StockVoidCallNI")
    for (p, t) in proofFiles do
      if let some pd := (p : System.FilePath).parent then IO.FS.createDirAll pd
      IO.FS.writeFile p t
      IO.println s!"  wrote {p}"
    IO.println s!"  {funcs.length} functions, {entries.length} entries"
  return (if ok && binOk && codeOk && gotOk && midOk then 0 else 1)
