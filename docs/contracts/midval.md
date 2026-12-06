# Contract: the mid-end validator `Opt.MidVal` (#1119, option (c))

Status: **stage 1: checker measured, soundness proved; per-function plumbing (layer 1) in
`lean-backend --midval-opt` / `cargo fv --midval`.** The checker is an executable definition
(`FV/Opt/MidVal.lean`, `lake exe midval-check`) measured on real dump pairs; on acceptance it
emits a certificate that `Opt.MidVal.checkCert` re-checks (`FV/Opt/MidValCert.lean`), and
**`Opt.MidVal.check_sound : checkCert f g cert = true → Opt.FunSimMU f g`** is proved with the
standard axioms (`FV/Opt/Proof/MidValSim.lean`; audit `scripts/audit/midval.lean`). Per function,
`lean-backend` decides `checkCertC` (the re-check with branch-condition hints, family 3) itself
and names a theorem about the source function (module 6 below); the executable level
(`lean-link`, `link-check`) is layer 2, not done.

## What it is for

In builds whose Cranelift `opt_level` is not `none` (`cargo fv --release`, crates raising
`opt-level` in a profile), cg_clif compiles Cranelift's optimised function `g` while `cargo fv`
compiles the unoptimised dump `f`; their bytes then differ (23.1 % parity on 9 release crates).
The validator decides, per function, whether `g` may be compiled in place of `f` while the
theorem stays about `f`; Cranelift's mid-end stays outside the trusted base, and a rejected
function is compiled from `f` as today.

## The check (`Opt.MidVal.check f g norm`)

`f` is the unoptimised dump after `Opt.ConstPhi.run` (Cranelift's own unreachable-code and
constant-phi removal, which run before the e-graph), `g` the optimised dump. Same header and
`sigDecls`, both well-formed (`Opt.check`), the same blocks in the same order with the same
parameter types (the entry block: the same parameters, ids included, since it receives the
function's arguments), the same dominator tree.

* **Terms.** Every value gets a hash-consed term: `param b i`, `res b k j` (result `j` of `f`'s
  statement `k` of block `b`, a skeleton statement), `node i` (a pure node with term operands,
  passed through the normaliser `norm`). Renaming, aliases, GVN, dead pure nodes and any
  placement of pure nodes are invisible.
* **Pure nodes** (`pureK`): `Opt.isPure`, `func_addr`, `tls_value`, the non-trapping float ops.
  `g` may evaluate one where `f` does not, so each must be total on its checked operand types:
  `Opt.check` types the `isPure` ones, `floatTyped` the float ones; `symbol_value`, `func_addr`
  and `tls_value` (`stuck` on a symbol missing from the image) are accepted in `g` only where `f`
  evaluated the same term no later.
* **Skeleton** (everything else) is matched in order, statement by statement, with term operands;
  terminators likewise. A skeleton statement of `f` without a counterpart is accepted only as: a
  load whose location is known (same memory version, address term, offset, type, access kind,
  explicit byte order; from a dominating store or load); a store of the value already known at
  its location; a `notrap` load (its value becomes an opaque term no compared position may
  contain); a trapping instruction with idempotent effects equal to a dominating one.
* **Memory versions**: Cranelift 0.135.0's `LastStores` with one region (cg_clif sets no alias
  region): every store, call, `call_indirect`, atomic, `fence` and `try_call` starts a version, a
  join of different versions starts one; explicit traps keep it.
* **Normaliser seam** (`Norm`): `Norm.id` in stage 1; the default is now `Norm.stdT f` (stage 2,
  below: `Norm.std`, the typed rules, then family 4). A stage-2 rewrite is one more `Norm` with a
  lemma that it preserves the value under `Clif.evalInst` (`NormSound`, or `NormSoundT f` for a
  rule that reads an atom's type). `midval-check --norm-id` measures with stage 1's `Norm.id`,
  `--norm-const` with family 1 alone (`evalConst`), `--norm-std` without the typed rules.

Rejected, with a reason: ISLE rewrites (`rewrite:*`), dead-store elimination (`alias:store`),
moved `can_move` loads, the two checker gaps below.

## Soundness (proved; names are new, nothing existing changes)

* `Opt.FunSimMU f g`: the simulation of `Opt.FunSimU` with the frame relation over memory
  (`Frame → Frame → Mem → Prop`); `FunSimU` cannot express load removal because memory is
  quantified away at every step. With `FunSimU.toMU`, `FunSimMU.trans` and the program-level
  lifting `runLoopX_refinesMU`, whose conclusion is that of `Opt.runLoopX_refinesU`.
* `Opt.MidVal.check_sound : checkCert f g cert = true → FunSimMU f g` (with the default
  normaliser `Norm.stdD f`; for any normaliser: `check_sound_norm : checkCert f g cert norm = true →
  NormSound norm → FunSimMU f g`, `check_sound_normT` under `NormSoundT f norm`,
  `check_sound_normD` under `NormSoundD f norm`), where `checkCert` re-checks the certificate the
  executable checker emits (`Opt.MidVal.emit`: the term table with a dominance site per term, the
  term of every value of `f` and `g`, the facts at each block's entry) and `NormSound` says the
  normaliser preserves values (`normSound_id`, `normSound_std`); `NormSoundT` in the frames where
  the atoms below the node are typed, `NormSoundD` where moreover the node's operands have values.
* Programs: `Opt.MidVal.validated_refines` — if every function of `q` is the one of `p` or a `g`
  with `checkCert (ConstPhi.run f) g cert = true` (`Validated`), then `∀ n xs xs', SRU syms xs xs'
  → ∃ n', XOutcomeRefines (runLoopX env p n xs) (runLoopX env q n' xs')` (same return values and
  final memory, same trap code, same exception; nothing claimed for a `stuck` or out-of-fuel
  source run). A removed load never removes a trap: its location holds a memory fact (accessed
  successfully, no writer since), so `f`'s load succeeds with the fact's value or is `stuck`
  (`evalInst_load_of_holds`); a dead load is removed only if `notrap` (`Clif.run` is `stuck`,
  never trapped, on a bad `notrap` access).
* Witnesses: `FVTest/Opt/MidValWitness.lean` decides `checkCert` (`native_decide`) on a real pair of
  the measured crates (memchr 2.8.3, `find_raw_impl`: two stores forwarded to loads, one across
  blocks, `stack_addr`s merged) and instantiates `check_sound` and `validated_refines` on it;
  `FVTest/Opt/MidValNegWitness.lean` shows `¬ FunSimMU f g` for three negative pairs (`neg_deadload`,
  `neg_stuckpure`, `neg_hoist`), hence `checkCert … cert = false` for **every** certificate.

## Proof modules (plan)

1. `FV/Opt/Proof/MidValMem.lean` — **done**: store-to-load and load-to-load facts in either byte
   order, never a trap (`load_of_store`, `load_of_load`; witnesses `MidValMemWitness.lean`).
2. `FV/Opt/MidValCert.lean` — **done**: the certificate `Cert` and `checkCert` (lists and arrays,
   structurally recursive; it reads `Opt.check`'s info of `f` and `g`), emitted by `emit` from
   `check`'s final state. Memory versions are not in the certificate: a writer drops every memory
   fact (one alias region), and each block's entry facts must be among the facts at the end of
   every predecessor (`CC.blockOk`), so the proof needs no dataflow fixpoint. Measured below:
   the same verdict as `check` on every pair.
3. `FV/Opt/Proof/SemSimM*.lean` — **done**: `ContM`, `IsSimM`, `CIOkM`, `TContM`, `HContM`,
   `TryOkMU`, `IsSimMU`, `FunSimMU` (the frame relation `R : Frame → Frame → Mem → Prop`; each
   local step matched from the same memory; after a call, a `try_call` return or at a handler the
   relation holds for every memory with the same symbols), `IsSimU.toMU`, `FunSimU.toMU`,
   `FunSimMU.refl`, `FunSimMU.trans`, `FunsSimMU`, the state relation `SRMU` with `SRU.toMU`,
   `runLoopX_refinesSRMU` and **`runLoopX_refinesMU`** (from `FunsSimMU p.funcs q.funcs`, exactly
   the conclusion of `runLoopX_refinesU`: `∀ n xs xs', SRU syms xs xs' → ∃ n',
   XOutcomeRefines …`); witness `SemSimMWitness.lean` (the ConstPhi witness pair, run to a return).
4. `FV/Opt/Proof/MidValTerm.lean` — **done**: term values `tmVal` (atoms read `f`'s registers, nodes
   are `evalNode` of earlier terms), stability (`tmVal_congr`), node terms (`tmVal_mapOperands`),
   `NormSound`/`normSound_id`; `MidValFloat.lean`: totality of the checker's pure nodes
   (`evalInst_pureK_total`, floats typed by `floatTyped`); `MidValFacts.lean`: the memory facts
   (`MemHolds`; load from a fact, fact from a load/store, idempotent store, `mergeK` memory
   independence); the `symbol_value`/`func_addr`/`tls_value` placement rule is the `defd` fact.
5. `FV/Opt/Proof/MidVal{Spec,Walk,Rel,Entry,Prefix,FStep,Match,Termin,Sim,Prog}.lean` — **done**:
   `checkCert_spec`, the walk case lemmas, the relation `Rel`/`MR` (positions in the same block, the
   rest of the walk succeeds, registers of both sides hold their terms' values, facts hold) and
   `MRW` (with equal register windows from the fresh values on), `g`'s pure prefix (`gPre_run`),
   steps of `f` alone (`rel_nop`, `rel_pure`, `rel_remove`), matched statements (`rel_matched`),
   terminators and `try_call` edges (`rel_term`, `rel_try`, `rel_enter`), `isSimMU`,
   **`check_sound`**, `validated_refines`; witnesses above.
6. Plumbing, layer 1 — **done** (per function; #1119 design issuecomment-7016017477):
   `FV/E2E/MidValPass.lean` (`midval_entry`, `midval_entryX`, the Stock path's
   `backend_correct_midval_*_semantic_return_pins`), `FV/E2E/MidValPassLegacy.lean` (legacy,
   unwinding and typed `backend_correct_midval_*`; docs/contracts/e2e.md "Through the mid-end
   validator"); `lean-backend --midval-opt <g.opt.clif>` runs `emitC` and decides `checkCertC`, then
   compiles `g` and names the composed theorem (`FVTest.Backend.FnVerdict.midvalVerdict`), or
   compiles `f` exactly as without the option; `cargo fv --midval` (plain mode, or `--lean-link
   --verified`) passes the `.opt.clif` of every function whose dump header's `opt_level` is
   not `none`. Witness `FVTest/Backend/MidValPassWitness.lean`, audit
   `scripts/audit/midval-e2e.lean`.
7. Plumbing, layer 2 — **done** (per executable; #1119 design issuecomment-7016795001): bundle
   entries with both dumps (`src_dump`, `Front.readSrcBundle`); `Link.midPairB` /
   `midValidatedB_sound` (`FV/Link/MidPair.lean`), re-decided by `link-check` (one more
   per-function check; the `_mid` binary theorems, `FV/E2E/MidValExecProven.lean`) and by
   `lean-link --verified` (`Link.midSource`, `midProg`, the `…_sourceMid` and `…TBMid` source
   theorems); docs/contracts/e2e.md "Executables through the mid-end validator", audit
   `scripts/audit/midsource.lean`, tamper test `scripts/midval-tamper-check.py`.

## Measured (2026-11-19, 9 release crates, 121,879 dump pairs)

Accepted 73,703 (60.5 %); of those, 72,862 / 73,695 (98.9 %) are byte-identical to stock when
compiled from `g` (ReleaseScope1's opt-input run); projected release parity 60.1 % (today 23.1 %);
with constant evaluation 63.3 % accepted. Rejections: ISLE rewrites 37.3 %, `call_indirect`
result types in `Opt.check` 1.5 % and `bitcast` typing 0.2 % (checker gaps, follow-up), symbol
placement 0.3 %, dead-store elimination 5 functions. fv-demo debug: 1,342 / 1,378 accepted, the
rest the two checker gaps. Details and per-crate tables: #1119 issuecomment-7009839377.

**Re-check (`midval-check --cert`, 2026-11-19, the same 121,879 pairs regenerated):** every pair
gets the same verdict and reason as `check` (10 autocfg probes differ only in their per-build
symbol hash); `checkCert (emit f g)` is `true` on all 73,703 accepted pairs. Time per accepted
pair: `check` median 91 µs (mean 157, p99 924, max 159 ms), `checkCert` median 33 µs (mean 56,
p99 320, max 54 ms; 4.1 s in total; second run, with the static site check `CC.sitesOk`). The 12
hand-made pairs: the 4 positive ones re-check `ok`, the 8 negative ones are rejected by `check`
(no certificate).

## Follow-up: the checker gaps (2026-11-19, agent MidendGaps1)

* **`call_indirect` and `bitcast`**: `checkCert` and `check` run `Opt.MidVal.wfCheck` instead of
  `Opt.check` (unchanged): `call_indirect` result types from the function's `sigDecls`
  (`sigDeclOf`), `bitcast` typed by width as `Clif.evalInst` evaluates it (`pureTypedM`). Proof
  side: `WfM` (`FV/Opt/Proof/MidValWf.lean`, `wfM_of_wfCheck`, the `DomInv` lemmas restated),
  `evalInst_pureK_totalM`, and the `call_indirect` step proved (`matched_ci`: same signature,
  callee and argument terms, memory reset at the call).
* **Hoisted `symbol_value`/`tls_value`/`func_addr`**: a separate mode, `checkCertSyms`
  (`check … (hoist := true)`, `midval-check --hoist`): `g` may evaluate such a node of `f` before
  `f` does. Theorem `check_soundSyms : checkCertSyms f g cert = true → globalsResolve f syms = true
  → FunSimMUAt syms f g` (`globalsResolve`: every such instruction of `f` names a symbol `syms`
  defines; decidable from the function and the symbol table, for link-check); program level
  `validated_refines_syms` (`ValidatedSyms syms`), through `runLoopX_refinesMUAt` (the
  `SemSimMU` chain restated for `FunsSimMUAt syms`, the old statements its instances).
  `checkCert` itself does not accept hoisting.
* **Negative witnesses**: `neg_call`, `neg_merge`, `neg_endian`, `neg_readonly`: `¬ FunSimMU`, so
  every certificate is rejected; `neg_type` is a true simulation (little-endian `load.i32` of a
  stored `i64` = `ireduce`), the checker is conservative there (`ty_check_rejects`).
* **Measured** (the 121,879 pairs regenerated; the stage-1 binary on the same dumps: 73,703):
  items 1+2 74,462 (61.1 %; +613 `call_indirect`, +146 `bitcast`; 1,210 former `call_indirect`
  pairs now fail on a rewrite), hoisting mode 74,477 (+15; 388 former placement pairs now fail on
  a rewrite). Every accepted pair re-checks `ok`. Newly accepted, compiled from `g` in
  ReleaseScope1's counterfactual: 1,079 / 1,086 identical to stock (items 1+2), 3 / 15 (hoisting).
  Witnesses on real pairs: `FVTest/Opt/MidValGapWitness.lean`.

## Stage 2: rewrites through the normaliser (agents MidendNorm1, MidendNorm2)

The default normaliser of `check`, `emit`, `checkCert` and `checkCertSyms` (`Norm.std`, since
the typed seam `Norm.stdT f`) grows one proved family at a time; `check_sound`'s text is
unchanged (`check_sound_normT h normSoundT_stdT`).

| family | normaliser step | proof | accepted (121,879 pairs) | accepted: identical to stock from `g` | projected release parity |
|---|---|---|---|---|---|
| stage 1 + gaps (`--norm-id`) | none | `normSound_id` | 74,462 (61.1 %) | 73,597 / 74,437 (98.9 %) | 60.5 % |
| 1: constant evaluation | `evalConst` | `normSound_evalConst` | 77,905 (63.9 %) | 76,767 / 77,880 (98.6 %) | 63.1 % |
| 2: single-node algebraic rules, first set | `Norm.alg` after `evalConst` | `normSound_alg` | 87,451 (71.8 %) | 80,622 / 87,406 (92.2 %) | 66.2 % |
| 2: second set | `Norm.alg2` before `Norm.alg` | `normSound_alg2`, `normSound_std` | 88,966 (73.0 %) | 81,681 / 88,921 (91.9 %) | 67.1 % |
| 3: branch conditions (`checkCertC`, hints) | none (`condPrep g hints` re-check) | `condPrep_simU`, `check_soundC` | 91,948 (75.4 %) | 84,317 / 91,898 (91.8 %) | 69.3 % |
| typed seam (`Norm.stdT f`) | `selTyped`, `redTyped` after `Norm.std` | `normSoundT_typed`, `normSoundT_stdT`, `check_sound_normT` | 103,615 (85.0 %) | 86,843 / 103,562 (83.9 %) | 71.3 % |
| 4: neutral and affine constants, constants right, narrowing (`Norm.stdT f = Norm.narrowN f 3`) | `idStep`, `affStep`, `swapStep`, `narrowStep` after the typed rules | `ruleSoundT_idStep`, `ruleSound_affStep`, `ruleSound_swapStep`, `ruleSoundT_narrowStep`, `normSoundT_stdT` | 108,839 (89.3 %) | not measured on the pairs | measured instead with `cargo fv test --release --lean-link --verified` on the 9 crates: 71.0 % → 73.9 % (86,490 → 89,929 of 121,767) |
| fold: constant-condition branches (`checkCertC`, fold requests) | none (`foldPre f bs` re-check) | `foldBr_simU`, `foldPre_simU`, `check_soundC` | 111,671 (91.6 %) | not measured on the pairs | 9 crates: 73.9 % → 75.6 % (89,929 → 92,018 of 121,767) |
| division by a constant (`checkCertC`, prep requests) | none (`divPre` inside `foldPre f bs`) | `divPre_simU`, `foldPre_simU`, `check_soundC` | 112,950 (92.7 %) | not measured on the pairs | 9 crates: 75.6 % → 76.4 % (92,018 → 92,975 of 121,767) |
| removed block parameters (`checkCertC`, prep requests) | none (`phiPre` inside `foldPre f bs`) | `phiOk_simU`, `phiPre_simU`, `foldPre_simU`, `check_soundC` | 114,082 (93.6 %) | not measured on the pairs | 9 crates: with the next row |
| unsigned comparisons with 0 (fold constants) | none (`zeroCmp` in `constEval`) | `zeroCmp_sound`, `constEval_sound`, `foldBr_simU`, `check_soundC` | 114,829 (94.2 %) | not measured on the pairs | 9 crates: see the bullet below |
| removed block parameters in functions with a `call_indirect` (`checkCertC`, prep requests) | none (`phiPre` with `phiOkM`, inside `foldPre f bs`) | `phiOkM_simU`, `CR.isSimWUM`, `phiPre_simU`, `check_soundC` | 115,674 (94.9 %) | not measured on the pairs | 9 crates: 77.0 % → 77.6 % (93,799 → 94,442 of 121,767) |
| swapped unit comparisons and parameters kept after the folds (`algStep2`; `checkCertC`, prep requests) | `icmpSwapUnit` in `Norm.alg2`; `foldPreK f bs` as a second copy | `ns_icmpSwapUnit`, `foldPreK_simU`, `check_soundC` | 116,600 (95.7 %) | not measured on the pairs | 9 crates: with the next row |
| 5: negations and nested truncations (`Norm.base`, after family 4) | `fam5Step`: `addNeg`, `mulNeg`, `redRed` (typed) | `ns_addNeg`, `ns_mulNeg`, `ruleSoundT_redRed`, `ruleSoundT_fam5Step`, `normSoundT_stdT` | 117,082 (96.1 %) | not measured on the pairs | 9 crates: 77.6 % → 78.1 % (94,442 → 95,064 of 121,767) |
| hoisting mode at link level (`placement:symbol_value`/`func_addr`; `symsCopy`, `Link.hoistCopy`, premise `globalsResolve` at the executable's symbol table) | none (`checkCertSyms` on `f`, `foldPre f bs` or `foldPreK f bs`) | `symsCopy_sound`, `checkCertSymsAt_sound`, `midValidatedSymsB_sound` | 118,210 (97.0 %) | not measured on the pairs | 9 crates: 78.1 % → 78.1 % (95,064 → 95,137 of 121,767) |
| division by a constant with magic numbers (`checkCertC`, prep requests) | none (`magicPre` inside `foldPre f bs` and `foldPreK f bs`) | `magicPre_simU`, `foldPre_simU`, `foldPreK_simU`, `check_soundC` | 118,813 (97.5 %) | not measured on the pairs | 9 crates: 78.1 % → 78.4 % (95,137 → 95,499 of 121,767) |
| 6: shifts and bitwise constants (`Norm.base`: `fam6Mul` first, `fam6Step` after family 5; `narrowId` in `narrowStep`) | `fam6Mul`, `shAmt` (typed), `reStep`, `narrowId` | `ruleSound_fam6Mul`, `ruleSoundT_shAmt`, `ruleSound_reStep`, `ruleSoundT_fam6Step`, `narrowId_val`, `ruleSoundT_narrowStep`, `normSoundT_stdT` | 119,273 (97.9 %) | not measured on the pairs | 9 crates: 78.4 % → 78.7 % (95,499 → 95,871 of 121,767) |
| 7: operand-dropping rewrites (`Norm.stdD f`: `dropStep` after `Norm.stdT f`) | `subAdd`, `addSub`, `absTyped` (typed) | `ruleSoundD_subAdd`, `ruleSoundD_addSub`, `ruleSoundD_absTyped`, `ruleSoundD_dropStep`, `normSoundD_stdD`, `check_sound_normD` | 119,833 (98.3 %) | not measured on the pairs | 9 crates: 78.7 % → 78.9 % (95,871 → 96,120 of 121,767) |
| A: branch folds through store-to-load forwarding (`checkCertC`, prep requests; `fwdOk`), and `icmp x x` (family 7) | `selfCmp` in `dropStep` (typed); `fwdPre f` before `foldPre`/`foldPreK` | `fwdOk_simMU` (from `check_sound`), `fwdFoldPre_simMU`, `fwdFoldPreK_simMU`, `ruleSoundD_selfCmp`, `check_soundC` | 120,258 (98.7 %) | not measured on the pairs | 9 crates: 78.9 % → 79.2 % (96,120 → 96,402 of 121,767) |
| 8: comparisons with an offset, saturating differences, products of constants, differences of sums (`Norm.stdD f`: `fam8Step` first) | `cmpOff`, `cmpSub`, `mulMul`, `subAdds`; `condChain` takes `icmp ne x, -k` against a branch on `x + k` | `ruleSoundD_cmpOff`, `ruleSoundD_cmpSub`, `ruleSoundD_mulMul`, `ruleSoundD_subAdds`, `ruleSoundD_fam8Step`, `normSoundD_stdD` | 120,867 (99.2 %) | not measured on the pairs | 9 crates: 79.2 % → 79.4 % (96,432 → 96,742 of 121,767) |
| 9: masks, narrowed shifts, complements, extensions, comparisons of extensions and of `<=>`, `select` as min/max, multiply-high (`Norm.stdD f`: `fam9Step` second) | `borMask` (also in `narrowStep`), `borMaskRe`, `notDec`, `redShl`, `redUn`, `extExt`, `extCmp`, `shipCmp`, `selMinMax`, `mulHi` (typed: `redShl`, `redUn`, `extCmp`, `mulHi`) | `borMask_val`, `ruleSoundD_notDec`, `ruleSoundD_redShl`, `ruleSoundD_redUn`, `ruleSoundD_extExt`, `ruleSoundD_extCmp`, `ruleSoundD_shipCmp`, `ruleSoundD_selMinMax`, `ruleSoundD_borMaskRe`, `ruleSoundD_mulHi`, `ruleSoundD_fam9Step`, `normSoundD_stdD` | 121,229 (99.5 %) | not measured on the pairs | 9 crates: 79.4 % → 79.6 % (96,742 → 96,882 of 121,767) |
| 10: pairs of constants, doubled sums, zero offsets (`Norm.stdD f`: `fam10Step` third) | `pairRe`, `dblRe`, `idNode`, `affZero` (typed) | `pairRe_val`, `dblOf_spec`, `idNode_val`, `ruleSoundD_affZero`, `ruleSoundD_fam10Step`, `normSoundD_stdD` | 121,441 (99.6 %) | not measured on the pairs | 9 crates: 79.6 % → 79.7 % (96,882 → 97,008 of 121,767) |

(Projected release parity: functions byte-identical to stock if every accepted function is
compiled from `g` and every rejected one from `f`, over the 121,750 functions of the
counterfactual.)

* **Family 1, constant evaluation** (`Opt.MidVal.evalConst`, `FV/Opt/Proof/MidValNormConst.lean`):
  an `isPure`, non-partial node with at least one operand, every operand an `iconst` term (floats
  included: `f32const`/`f64const` are `iconst` at a float type), is the constant `Clif.evalInst`
  gives it in a frame holding those constants. No rewrite rule is involved: wrap-around, shift
  amounts ≥ width, signedness, `i128` and float bit patterns are `evalInst`'s by construction, and a
  node `evalInst` does not evaluate to one value is left alone. Proof:
  `normSound_evalConst : NormSound evalConst` (a pure node with operands reads neither the frame's
  function nor its slots, `evalInst_isPure_frame`; nor memory, `evalNode_pureK_mem`; its
  operands' term values are the collected constants, `mapM_lookup`, `tmVal_of_constOf`).
  Measured (2026-11-19, the 121,879 pairs regenerated, the same binary with and without
  `--norm-id`): +3,443 accepted, 0 lost, every accepted pair re-checks `ok`; all 3,443 newly
  accepted functions are Lean-compiled and verified from `g` in ReleaseScope1's counterfactual,
  3,170 of them byte-identical to stock. Hoisting mode: 74,477 → 77,932. Witnesses
  (`FVTest/Opt/MidValNormWitness.lean`): a real pair (crypto-bigint's `criterion`
  `InsertionHole<f64>::drop`, `imul 1, 8` → `iconst 8` passed to `memcpy`: rejected by `Norm.id`,
  `checkCert` decided, `real_simMU`, `real_refines`); `ishl.i32 1, 33 = 2` (the amount is taken
  modulo the width) and `sshr.i8 -128, 1 = -64` accepted, the look-alike folds to `0` and `64`
  rejected and shown to be no simulation, so every certificate is rejected (`shift_rejected`,
  `sshr_rejected`).
* **Family 2, single-node algebraic rules** (`Opt.MidVal.Norm.alg` = `Norm.guard algStep`,
  `FV/Opt/Proof/MidValNormAlg.lean`), tried where `evalConst` leaves the node alone
  (`Norm.std = Norm.orElse evalConst (Norm.orElse Norm.alg2 Norm.alg)`, second set below).
  Each rule maps a node to a node over existing terms with the same value under
  `Clif.evalInst` in every frame, ill-typed operands included (no
  typing premise): it reads an operand's structure only through `nodeAt` (a node whose operands
  are earlier) and `constAt` (a constant of the given type), and `Norm.guard` keeps a result only
  if every occurrence of it in the table has its operands earlier.
  - `selIcmp`: `select ty c 1 0` with `c` an `icmp` is `c` at `i8` and `uextend ty c` at a wider
    type; `select ty c 0 1` is the same of the inverted `icmp` (`IntCC.inv`, interned first by
    `auxTms`). Not for a `c` that is not an `icmp` (it need not be 0/1).
  - `mulPow2`: `imul ty x c` (either operand order) with `c` the constant `2^k` of type `ty`,
    `0 < k < width`, is `ishl ty x k` (the amount a constant of type `ty`, interned first).
  - `addStack`: `iadd ty s c` (either order) with `s` a `stack_addr ty slot off` and `c` a
    constant of type `ty` is `stack_addr ty slot (off + c)`, `c` read as signed (the address is
    taken modulo `2^width` on both sides).
  - `redExt`: `ireduce ty (extend op uty x)` with `x` a node whose result type `xt` is known
    (`nodeTy`), `xt` and `ty` narrower than `uty`: `x` if `xt = ty`, `extend op ty x` if `xt` is
    narrower, `ireduce ty x` if wider. Not for an atom `x` (a parameter, load or call result):
    its type is not in the table, and for an operand of another width the rewrite is false.

  These mirror Cranelift's mid-end rewrites seen in the dumps (`select`-of-`icmp` in
  `opts/selects.isle`, `imul` by a power of two in `opts/arithmetic.isle`, `ireduce`-of-extend in
  `opts/extends.isle`, and the `stack_addr` offset fold), and are proved directly against
  `Clif.evalInst`: `FV/Opt`'s proven 0.136.1 `simplify` rules carry a forward, typed obligation
  (`SimplifySound`: under a typed `GraphModel`, a candidate has the value the node has, if it has
  one), not the every-frame equality `NormSound` needs. Proof: `ruleSound_selIcmp`,
  `ruleSound_mulPow2`, `ruleSound_addStack`, `ruleSound_redExt`, `normSound_alg`, `normSound_std`.
  Measured (2026-11-19, the same 121,879 pairs; #1136's binary against this one): 77,905 → 87,451
  (+9,546), 0 lost, every accepted pair re-checks `ok`; 9,526 of the newly accepted functions are
  Lean-compiled and verified from `g` in ReleaseScope1's counterfactual (20 have no record there),
  3,855 of them byte-identical to stock (compiled from `f` today, they are not). Hoisting mode:
  77,932 → 87,518. Witnesses (`FVTest/Opt/MidValAlgWitness.lean`): per rule a hand-made pair
  accepted and rejected by family 1 alone, and a look-alike rejected (`select` of a non-`icmp`
  condition and the wrong extension in `redExt`'s place shown to be no simulation); three real
  pairs (`imul v1, 4` → `ishl v1, 2`; `iadd (stack_addr ss0), (imul 0, 8)` → `stack_addr ss0`;
  `select (icmp eq x, -1), 0, 1` and its `ireduce.i32` → `uextend` of `icmp ne x, -1`), each
  rejected by family 1 alone, `checkCert` decided, simulation and program refinement.
* **Family 2, second set** (`Opt.MidVal.Norm.alg2` = `Norm.guard algStep2`,
  `FV/Opt/Proof/MidValNormAlg2.lean`), tried before the first set; the same discipline (every
  frame, no typing premise). Cranelift's canonical forms:
  - `icmpSwap`: `icmp cc ty a b` with `a` a constant and `b` not is `icmp (swap cc) ty b a`;
  - `icmpBool`: with `u` an `icmp` (at `i8`) or its `uextend` to a type wider than `i8`,
    `icmp eq u 1` / `icmp ne u 0` is that `icmp`, `icmp eq u 0` / `icmp ne u 1` its inversion;
  - `icmpUnit`: `icmp ult x 1` is `icmp eq x 0`, `icmp uge x 1` is `icmp ne x 0` (the `0`
    interned first), `icmp ugt x 0` is `icmp ne x 0`, `icmp ule x 0` is `icmp eq x 0`;
  - `subNeg`: `isub 0 x` is `ineg x`; `mulTwo`: `imul x 2` (either order) is `iadd x x`, and
    `shlOne`: `ishl x c` with a constant amount `c ≡ 1` modulo the width is `iadd x x` too (so that
    `g`'s shift by one still meets the first set's former normal form);
  - `bmaskBool`: `bmask.i8 c` with `c` an `icmp` is `ineg.i8 c`; `xorNot`: `bxor x -1` (either
    order) is `bnot x`.

  Proof: `ns_icmpSwap`, `ns_icmpBool` (`boolAt_val`), `ns_icmpUnit`, `ns_subNeg`, `ns_mulTwo`,
  `ns_shlOne`, `ns_xorNot`, `ns_bmaskBool`, `ruleSound_algStep2`, `normSound_alg2`,
  `normSound_std`. Measured (2026-11-19, the same pairs; the first set's binary against this one):
  87,451 → 88,966 (+1,515), 0 lost, every accepted pair re-checks `ok`; all 1,515 newly accepted
  functions are Lean-compiled and verified from `g`, 1,059 byte-identical to stock. Hoisting
  mode: 87,518 → 89,065. (Without `shlOne`, 17 pairs the first set accepted were lost: `imul x 2`
  became `iadd x x` while `g`'s `ishl x 1` stayed.) Witnesses
  (`FVTest/Opt/MidValAlg2Witness.lean`): per rule a hand-made pair accepted and rejected without
  the second set, and a look-alike rejected (an `icmp` compared with `2`, `icmp ult x 2` against
  `icmp eq x 0`, and `bmask` of a non-`icmp` shown to be no simulation); five real pairs (`isub 0,
  x`; `imul x, 2`; `icmp ule 48, x`; `icmp ult x, 1`; `icmp eq (select (icmp eq x, -1), 0, 1), 1`),
  each rejected without the second set, `checkCert` decided, simulation and program refinement.
* **Family 3, branch conditions** (`Opt.MidVal.checkCertC`, `FV/Opt/MidValCond.lean`; proofs
  `FV/Opt/Proof/MidValCondSim.lean`, `FV/Opt/Proof/MidValCondProg.lean`). Cranelift's mid-end
  drops the zero test of a `brif` condition: `f` branches on `icmp ne x, 0` (or `icmp ugt x, 0`,
  `icmp ult 0, x`, an `uextend`/`sextend` of the condition, or a chain of these) where `g` branches
  on `x`. These are not value rewrites (`icmp ne x, 0` is `0`/`1`, `x` is not), so they are not a
  `Norm` rule; they hold only where the value is used as a branch condition (`brif` takes its
  `then` successor iff the value is non-zero). The validator does not relax the terminator
  comparison of `checkCert`. Instead:
  - `condPrep g hints` is `g` with, in each hinted block whose terminator is `brif c t e` with `c`
    below `g.freshValue`, fresh statements appended that rebuild `f`'s wrapper chain on `c`
    (`z = iconst ty 0; r = icmp ne c, z`, `r = uextend.ty c`, …, values numbered from
    `g.freshValue` on) and the terminator `brif r t e`. Only wrappers that keep the condition's
    truth whenever they evaluate are inserted (`Wrap.ok`: `icmp ne` with `0` on either side,
    `icmp ugt y, 0`, `icmp ult 0, y`, `extend`); any other hint leaves the block unchanged. A
    hint is a block id with a wrapper chain: it is untrusted (computed by `checkC`, the relaxed
    executable check), `condPrep` is built from `g` and the hints only, so a wrong hint can only
    make the re-check reject.
  - `refsOk g` (side condition, checked in `checkCertC`): every operand of every statement and
    terminator of `g` is below `g.freshValue`. `g.freshValue` is computed from the values `g`
    defines (block parameters, results), not from those it reads; without the test a statement
    of `g` could read a value numbered at or above it, which the inserted statements of
    `condPrep` write, so `g` and the copy would read different registers there (the proof's
    frame relation equates them only below `g.freshValue`).
  - `checkCertC f g cert hints` = `checkCert f g cert` for no hints, else `refsOk g &&
    checkCert f (condPrep g hints) cert`; `checkCertSymsC` the same for the hoisting mode. The
    compiled function stays `g`: the copy exists only inside the check, and the inserted values
    are read only by the copied `brif` (so the zero / non-zero equivalence is used only at that
    branch, never where a value is observed).

  Theorems (new names; nothing on main restated): `condPrep_simU : refsOk g = true → FunSimU
  (condPrep g hints) g` (the inserted statements are stuttering steps that write only values
  `g` never reads; both take the same successor at the `brif`, `prepChain_ok`),
  `check_soundC_norm`, `check_soundC` (`checkCertC f g cert hints = true → FunSimMU f g`, by
  `check_sound_norm` and `FunSimMU.trans`), `check_soundSymsC`, `checkedC_simMU`,
  `ValidatedC`/`ValidatedSymsC` (every `Validated` list is one: `Validated.toC`),
  `validatedC_refines`, `validatedC_refines_syms` (the conclusions of `validated_refines`/
  `validated_refines_syms`). Measured (2026-11-19, the same 121,879 pairs, `midval-check --cond
  --cert`; #1138's binary against this one): 88,966 → 91,948 (+2,982), 0 lost, every accepted
  pair re-checks `ok` with `checkCertC` and the emitted hints; 2,977 of the newly accepted
  functions are Lean-compiled and verified from `g` (5 have no record), 2,636 byte-identical to
  stock. Hoisting mode: 89,065 → 92,096. Witnesses (`FVTest/Opt/MidValCondWitness.lean`): `brif (icmp
  ne x, 0)` and `brif (uextend.i64 x)` against `brif x` accepted and rejected without hints; the
  look-alikes `brif (icmp eq x, 1)` and `brif (icmp ugt x, 1)` against `brif x` rejected, shown to
  be no simulation (`eq_not_sim`, `ugt1_not_sim`), so every certificate with every hint list is
  rejected (`eq_rejected`, `ugt1_rejected`); two real pairs (crypto-bigint: `brif (uextend.i64
  (load.i8 …))` → `brif (load.i8 …)`; `brif (icmp ne …, 0)` in a proptest runner with
  `try_call`s), each rejected without hints, `checkCertC` decided, simulation and program
  refinement.
* **Typed seam** (agent MidendNorm4; design: #1119 issuecomment-7024569975). Two rewrites seen
  in the dumps depend on an atom's width, which the term table does not hold; in an arbitrary
  frame an atom's register may hold a value of any type, so no every-frame equality (`NormSound`)
  covers them. The seam:
  - Compiler side (`FV/Opt/MidVal.lean`): `atomTy f` is the static type of an atom of `f` (block
    parameters' declared types; statement results' `Inst.resultTypes`, calls through the extern
    signatures, `call_indirect` through `sigDeclOf`; `none` for `poison`); `tyAt` gives a term's
    type (a node's `nodeTy`, an atom's `atomTy`). `selTyped`: `select ty c 1 0` / `select ty c 0
    1` with `c` an integer-typed term that is not an `icmp` is `icmp ne/eq tc c 0` at `i8`, its
    `uextend ty` wider (the `0` and the comparison are looked up with `findTm`; the untrusted
    `intern` interns them first, `internSelAux`). `redTyped`: `ireduce ty (extend op uty x)` with
    `x` an atom of static type `xt`, both narrower than `uty`: `x`, `extend op ty x` or
    `ireduce ty x` (as `redExt` for a node `x`). `Norm.stdT f = Norm.orElse Norm.std (Norm.guard
    (typedStep (atomTy f)))` was the default of `check`, `emit`, `checkCert`, `checkCertSyms`,
    `checkCertC`, `checkC`, `emitC` (a default that reads `f`), and of `midval-check`, until
    family 4 (below).
  - Obligation (`FV/Opt/Proof/MidValTerm.lean`): `AtomsTyped f tms fr mem i` (every atom reachable
    from `i`'s operands through node operands, `TmReach`, that has a static type holds a value of
    it in `fr`) and `NormSoundT f norm` (the normalised term has the node's value in every frame
    where `AtomsTyped` holds); `NormSound.toT`. The simulation evaluates a normalised node only in
    `f`'s frame at a point where its operands' sites are no later, so every atom below it is
    available there and typed by the run-time invariant (`Inv.regs`) and `wfCheck`'s typing
    (`atomTy_tm`, `reach_site`, `atomsTyped_of`, `FV/Opt/Proof/MidValTyped.lean`).
  - `HypT` is `Hyp` with `NormSoundT f norm` (`Hyp.toT`); the simulation lemmas taking `Hyp` have
    `…T` versions taking `HypT` (the two that use the normaliser, `TV_pureOkT` and `gStmtT`, get
    `AtomsTyped` from `HypT.atomsTyped`), and the old names are corollaries with their text.
    Theorems (new names): `check_sound_normT : checkCert f g cert norm = true → NormSoundT f norm →
    FunSimMU f g`, `check_soundSyms_normT`, `check_soundC_normT`; `check_sound`, `check_soundSyms`,
    `check_soundC` keep their text and are proved by them with `normSoundT_stdT : NormSoundT f
    (Norm.stdT f)` (`ruleSoundT_selTyped`, `ruleSoundT_redTyped`, `normSoundT_typed`,
    `FV/Opt/Proof/MidValNormTyped.lean`).
  - Witnesses (`FVTest/Opt/MidValTypedWitness.lean`): `select (icmp eq x, 0), 0, 1` against
    `select x, 1, 0` (`x` an `i32` parameter) and `ireduce.i16 (uextend.i64 x)` against `x`,
    `uextend.i16 x`, `ireduce.i16 x` (`x` of `i16`, `i8`, `i32`) accepted and rejected by
    `Norm.std`; the look-alikes `uextend.i64 (icmp ne x, 0)` against `select x, 0, 1` and the
    `i16` pair with an `i32` atom rejected, shown to be no simulation, so every certificate is
    rejected (`sel_rejected`, `red_rejected`); two real pairs (clap_builder in crypto-bigint's
    test build: `br_table (ireduce.i32 (uextend.i64 (load.i8 …)))` → `br_table (uextend.i32
    (load.i8 …))`; `select (icmp eq (load.i64 …), 0), 0, 1` → `select (load.i64 …), 1, 0`), each
    rejected by `Norm.std`, `checkCert` decided, simulation and program refinement. Measured
    (2026-11-19, the same 121,879 pairs, `midval-check --cond --cert`, family 3's binary against
    this one): 91,948 → 103,615 (+11,667), 0 lost, every accepted pair re-checks `ok`; 11,664 of
    the newly accepted functions are Lean-compiled and verified from `g` (3 have no record), 2,526
    byte-identical to stock. Hoisting mode: 92,096 → 104,468.
* **Family 4: neutral and affine constants, constants on the right, narrowed `ireduce`** (agent
  MidendNorm5; classification of the 8,669 `rewrite:operand` rejections: #1119
  issuecomment-7059025455). Four steps after the typed rules, each a normaliser with its lemma
  (`FV/Opt/Proof/MidValNormFam4.lean`), after Cranelift 0.135.0's rules (identical in 0.136.1):
  - `idStep` (typed; `arithmetic.isle` `x*1`, `x+0`, `bitops.isle`): `op ty x k` with `k` a neutral
    constant of type `ty` (`rNeutral`: `0` for `iadd`/`isub`/`bor`/`bxor`, `1` for `imul`, `-1`
    for `band`), or `op ty k x` with `op` commutative (`commOp`), is `x` when `tyAt` gives `x`
    the type `ty`. `ruleSoundT_idStep` (`rNeutral_spec`, `commOp_spec`); with no value for `x`
    neither side has one.
  - `affStep` (`cprop.isle` reassociation): `iadd ty x k`, `iadd ty k x` with `x` an `iadd` of a
    constant, and `isub ty x k` are `iadd ty y K` with the constants added up (`affPlan`;
    `isub x k = iadd x (-k)`); the constant is looked up (`findTm`) and interned first
    (`affAux`). `ruleSound_affStep` (no typing: both sides read `y` at `ty`).
  - `swapStep` (`cprop.isle` "constants to the right"): `op ty k x` is `op ty x k` for `iadd`,
    `imul`, `band`, `bor`, `bxor`, `umin`, `umax`, `smin`, `smax`. `ruleSound_swapStep`.
  - `narrowStep n` (typed; `extends.isle` 86–91): `ireduce ty (op wty a b)` with `op` one of
    `iadd isub imul band bor bxor`, `a`, `b` of static type `wty` wider than `ty`, is
    `op ty a' b'` with `a'`, `b'` the terms of `ireduce ty a`, `ireduce ty b` under `n`
    (`redOf`; the checker interns them first with the same normaliser, `narrowAux`, `internD`),
    then `affStep`/`swapStep` on that node. `ruleSoundT_narrowStep : NormSoundT f n → RuleSoundT f
    (narrowStep n (atomTy f))` (`setWidth_ring`, `redOf_spec`, `AtomsTyped.of_ops`).
  - `Norm.base f` = the typed default before, then `idStep`, `affStep`, `swapStep`;
    `Norm.narrowN f (k + 1)` = `Norm.base f`, then `narrowStep (Norm.narrowN f k)`; the default is
    `Norm.stdT f = Norm.narrowN f 3`. `normSoundT_base`, `normSoundT_narrowN`; `normSoundT_stdT`
    keeps its text and moves to `FV/Opt/Proof/MidValNormFam4.lean`. `intern` is `internD 4`
    (auxiliary terms interned recursively; untrusted, a missed term only rejects).
  - Witnesses (`FVTest/Opt/MidValFam4Witness.lean`): `imul x, 1` and `iadd 0, x` against `x`,
    `(x + 3) - 5` against `x + (-2)`, `band 255, x` against `band x, 255`, `ireduce.i32 (imul x,
    5)` against `imul.i32 (ireduce.i32 x), 5` accepted, each rejected by the normaliser before
    family 4; the look-alikes `iadd x, 1` and `isub 0, x` against `x`, `(x + 3) - 5` against `x +
    8`, `isub 7, x` against `isub x, 7`, `ireduce.i32 (ushr x, 1)` against `ushr.i32 (ireduce.i32
    x), 1` rejected, shown to be no simulation, so every certificate is rejected; the two typed
    steps are no `NormSound` normalisers (`idStep_not_normSound`, `narrowStep_not_normSound`: a
    frame whose parameters hold values of other types); four real pairs (blake2 `x*1` in a
    `memcmp` call, regex_syntax `isub x, K` and a constant-left operation, core's `<u32 as
    Mul>::mul` narrowed `imul`), each rejected before family 4, `checkCert` decided, simulation
    and program refinement.
  - Measured (2026-11-21, the same 121,879 pairs, `midval-check --cond --cert`, main 70b91376d's
    binary against this one): 103,615 → 108,839 (+5,224, 89.3 %), 0 lost, every accepted pair
    re-checks `ok`; `rewrite:operand` 8,669 → 3,194; check time 52.5 → 54.9 s summed over the
    pairs. Cumulative per step: `idStep` 107,274, `+ affStep` 107,620, `+ swapStep` 107,981,
    `+ narrowStep` 108,839.
    `cargo fv test --release --lean-link --verified` on the 9 crates (main 70b91376d's tools →
    this one's): binary check 48/48 → 48/48, verified 121,767 → 121,767, tests the same as stock's
    on all 9 both ways, validated 102,433 → 107,461 (84.1 → 88.3 %), byte-identical to stock
    86,490 → 89,929 (71.0 → 73.9 %).
* **Constant-condition branch folding (`rewrite:blocks`)** (agent MidendCfg1; design note #1119
  issuecomment-7059042402). Cranelift's mid-end turns a `brif`/`br_table` whose condition is a
  constant into a `jump` and drops the blocks that became unreachable; the comparison needs the
  same blocks in the same order, so every such pair was rejected (`rewrite:blocks`, and
  `rewrite:domtree`/`rewrite:term` where the block set survived). The validator folds the same
  branches of `f`, in a copy, before the comparison:
  - Compiler side (`FV/Opt/MidValFold.lean`): `constEval K i` is the constant of an `iconst`, or
    of a pure, non-partial instruction with operands whose operands have constants in `K`
    (`Clif.evalInst` in a frame holding `K`, as family 1); `kTable f` (untrusted) collects
    constants by passes over the statements; `kLook f.freshValue` keeps those below the fresh
    value; `kOk f K` checks them: no block parameter has a constant, and a statement that defines
    a value with a constant defines only that value and `constEval K` gives the constant.
    `foldBr f bs`: when `kOk`, the `brif`/`br_table` of the blocks `bs` on a value with a
    constant become the `jump` the constant selects; `foldPre f bs = ConstPhi.run (foldBr f bs)`
    (the blocks that became unreachable removed, and the constant phis of the new graph).
  - Entry: `checkCertC` (compiler side; its theorems keep their text). A hint with an empty
    wrapper chain, which `condPrep` leaves alone and `emitC` never emitted before, is a fold
    request; with fold requests `bs` (`foldBlocks hints`), `checkCertC f g cert hints = refsOk g
    && checkCert (foldPre f bs) (condPrep g hints) cert` with the default normaliser of `foldPre f
    bs`; without them it is unchanged (`checkCertC_nil` still holds by `rfl`). `checkC`
    (untrusted) tries it when `checkC0` (the former `checkC`) rejects, for the blocks whose
    branch is a `jump` in `g` (`foldCands`), not in the hoisting mode, and only when a branch
    folds and the folded blocks are `g`'s; `emitC` emits against `foldPre f bs`. Every caller
    decides through it with the same pair: `lean-backend --midval-opt` and `Link.midPairB`
    (link-check's `…_mid` binary theorems, lean-link's `midSource`), so they decide the same
    thing; no theorem statement and no E2E theorem name changes.
  - Proof (`FV/Opt/Proof/MidValFold.lean`): **`foldBr_simU : FunSimU f (foldBr f bs)`**,
    **`foldPre_simU : FunSimU f (foldPre f bs)`** (with `ConstPhi.run_simU`). The frame relation
    `FR`: the same point of a block `b` of `f`, the same registers and slots, the folded frame
    with `foldBlock`'s terminator, and `KInv`: every register whose value has a constant holds
    it or nothing. A register is written only by its definitions (statement results, block
    parameters, which have no constant, and `try_call` results and exception payloads at
    `f.freshValue` and above), and a definition of a value with a constant evaluates to it once
    its operands hold theirs (`constEval_sound`: `evalInst_ops`, `evalInst_isPure_frame`,
    `evalInst_pureK_mem`); at a folded branch the source reads the condition, so it enters the
    block the `jump` enters. `check_soundC_norm` and `check_soundC_normT` are re-proved with the
    fold branch `(foldPre_simU f bs).toMU.trans ((check_sound h).trans (condPrep_simU hR).toMU)`;
    `check_soundC`, `checkedC_simMU`, `ValidatedC`, `validatedC_refines` and the E2E and Link
    theorems on them cover the folded pairs, about the original `f`.
  - Witnesses (`FVTest/Opt/MidValFoldWitness.lean`): `brif (icmp ult 64, 0)`, a constant of
    the entry block branched on in another block, and `br_table` on a constant, each against
    the `jump` and without the dropped blocks, accepted and rejected without folding (by
    `check` and by `checkC0`); negative: a branch on a parameter is not folded
    (`param_not_folded`), the fold keeps the selected block and drops the other
    (`ult_blocks`), and the pairs against a `jump` on a parameter, against `g` keeping the other
    block, and against a `br_table` folded to the wrong entry are rejected, no simulation, so
    every certificate with every hint list is rejected (`param_rejected`,
    `keep_wrong_rejected`, `table_rejected`); three real pairs (crypto-bigint: criterion's
    `brif (icmp ule (imul 160, 48), 4096)`; a `br_table` on `ireduce.i32` of another block's
    constant with a `try_call`; memchr: a quickcheck `brif` on a block parameter that is a
    constant once constant-phi removal has run, formerly `rewrite:domtree`), each rejected by
    `checkC0`, `checkCertC` decided, simulation and program refinement.
  - Measured (2026-11-21, the same 121,879 pairs, `midval-check --cond --cert`, #1151's binary
    against this one): 108,839 → 111,671 (+2,832, 91.6 %), 0 lost, every accepted pair
    re-checks `ok`; gained from `rewrite:blocks` 2,012, `rewrite:domtree` 719, `rewrite:term`
    101. `rewrite:blocks` 4,809 → 976 (966 of them with a condition that is not a constant
    tree: loads, parameters, calls). Of the 3,709 constant-condition pairs, 3,699 pass the block
    comparison: 1,964 accepted, 1,515 now first fail on a removed division by a constant
    (`skeleton-removed div`), 215 on `rewrite:operand` (136 of them `jump` arity). Check time
    summed over the pairs 54.9 → 57.1 s, re-check 17.0 → 17.8 s.
    `cargo fv test --release --lean-link --verified` on the 9 crates (#1151's tools → this
    one's): binary check 48/48 → 48/48, verified 121,767 → 121,767, left out of the region 1 → 1,
    tests the same as stock's on all 9 both ways, validated 107,461 → 110,220 (88.3 → 90.5 %, up
    on every crate), byte-identical to stock 89,929 → 92,018 (73.9 → 75.6 %).
  - Selection (`lean-backend --midval-opt`, `FVTest/Backend/Main.lean`): a validated `g` is
    compiled only if link-check's `outFits` check over the invoked externs (`okRWithTSRI`,
    `LinkSys.OkTRI`, #1086) is no worse for it than for `f` (`outScopeLeB f g`: every extern `g`
    invokes, that is calls directly or, when `g` has an indirect call, declares, either fits
    `g`'s stack-argument area or is invoked by `f` and does not fit `f`'s; `outScopeB_of_le`:
    then `outFitsIWithB F f (callStack f) → outFitsIWithB F g (callStack g)` for every program
    `F`, which `lean-backend` does not know); otherwise `f`, as without `--midval-opt`. A fold
    can drop `g`'s only call of an extern with stack arguments that `g` still declares. Until
    #1152 the test was over every declared extern (`outScopeB`), and such a `g` fell back to `f`
    (crypto-bigint release: 41 functions on 2026-11-21, 39 on main 9f5c052fb; without any test
    they left the executable's region, left out 1 → 42). With the check over the invoked
    externs, link-check keeps them in the region and `lean-backend` compiles `g` (measured
    2026-11-30, plain `cargo fv test --release`,
    main 9f5c052fb → #1152 at the same paths: crypto-bigint 0.7.11 39 → 0 such fallbacks, k256
    0.14.0 15 → 0, blake3 and serde_json 0 → 0; the 54 functions' code is now byte-identical to
    stock's and no other function's bytes change; binary check, coverage and tests unchanged).
* **Division by a constant (`skeleton-removed div`)** (agent MidendCfg1; classification #1119
  issuecomment-7063434831). Cranelift's mid-end rewrites a `udiv`/`sdiv`/`urem` whose divisor is
  a constant (`opts/arithmetic.isle`, and the magic-number lowering); the statement skeleton of
  `g` then lacks `f`'s division and every such pair was rejected (2,642 pairs). The validator
  rewrites the same divisions of `f`, in the same copy as the fold, before the comparison:
  - Compiler side (`FV/Opt/MidValFold.lean`): `divPre f bs`, when `kOk f K` (the fold's
    constants), rewrites in the blocks `bs` a division `v = op x, y` whose divisor `y` has the
    constant `c` of the division's type: `udiv`/`sdiv` by 1 into `imul x, y`, `urem` by 1 into
    `iconst 0`, `udiv` by `2^k` (`k ≥ 1`) into `s = iconst k; v = ushr x, s`, `urem` by `2^k`
    into `s = iconst (2^k - 1); v = band x, s`. The inserted values `s` come from `gapVals f`
    (untrusted): values below `f.freshValue` that `f` never mentions, checked by `supplyOk`, so
    `f.freshValue` and the `try_call` result windows stay the same; otherwise `f`. `foldPre f bs
    = ConstPhi.run (foldBr (divPre f bs) bs)`; the requests are the fold requests (`foldBlocks
    hints`), and `foldCands` also offers the blocks with a division. Divisor 0 (the division
    traps), `srem`, `sdiv` by `2^k` (rounding toward zero) or by `-1` (the minimum traps) and
    the magic-number divisions are left alone (the magic-number ones are rewritten since
    `magicPre`, the last bullet of this section).
  - Entry: unchanged (`checkCertC`, `checkC`'s re-check after `checkC0` rejects; the failure of
    the re-check is marked `[prep]`); no theorem statement and no E2E theorem name changes.
  - Proof (`FV/Opt/Proof/MidValDiv.lean`): **`divPre_simU : FunSimU f (divPre f bs)`** and
    **`foldPre_simU : FunSimU f (foldPre f bs)`** (moved here from `MidValFold.lean`, the same
    statement, now through `divPre_simU`, `foldBr_simU` and `ConstPhi.run_simU`). `divRw_spec`:
    when a rewrite applies, the divisor is the constant and the division does not trap
    (`udiv_pow2`, `urem_pow2`: `BitVec` division by `2^k` is the shift, the remainder the mask;
    by 1 the identity and 0). The frame relation `DR`: the same block of `f`, the same slots,
    registers equal outside the inserted values `S`, the rewritten body related statement by
    statement (`BodyRel`), and `KInv`; an original statement steps as the rewritten one or its
    two statements (`div_step`), and every other step of `f` is matched by the same step
    (`DR.stepA`, `DR.stepC`, calls and `try_call` edges through `DR.isSimU`); `S` is disjoint
    from every value `f` uses and lies below `f.freshValue`, so no block argument, call result
    or exception payload touches it.
  - Witnesses (`FVTest/Opt/MidValDivWitness.lean`): `udiv x, 8` against `ushr x, 3`, `urem x,
    8` against `band x, 7`, `udiv`/`sdiv x, 1` against `x`, accepted and rejected without the
    rewrite; negative: the wrong shift (`ushr x, 2`), signed for unsigned (`sdiv x, 8` against
    `ushr x, 3`; `sdiv` is not rewritten, `sdiv_not_rewritten`), unsigned for signed (`udiv x,
    8` against `sshr x, 3`) and the wrong mask (`band x, 8`) are rejected and no simulation, so
    every certificate with every hint list is rejected (`shift_rejected`, `signed_rejected`,
    `unsigned_rejected`, `mask_rejected`); divisor 0 and `sdiv` by -1 are left alone
    (`div0_not_rewritten`, `sdivm1_not_rewritten`) and their pairs rejected; four real pairs
    (crypto-bigint: num_integer's `urem` by `2^k`, clap_builder's `udiv` by 1; serde_json's
    `udiv` by `2^k`; blake2: a `urem.i32` by a constant computed from constants), each rejected
    by `checkC0`, `checkCertC` decided, simulation and program refinement.
  - Measured (2026-11-21, the same 121,879 pairs, `midval-check --cond --cert`, main 9eb01aeb2's
    binary against this one): 111,671 → 112,950 (+1,279, 92.7 %), 0 lost, every accepted pair
    re-checks `ok`; gained from `skeleton-removed div` 1,241, `rewrite:operand` 35,
    `rewrite:blocks` 2, `rewrite:domtree` 1. `skeleton-removed div` 2,642 → 460 (394 of them the
    magic-number divisions, not covered: their proof is the `BitVec` multiply-high identity per
    width and sign, several days for 0.33 % of the pairs). Check time summed over the pairs 57.1
    → 61.5 s.
    `cargo fv test --release --lean-link --verified` on the 9 crates (main with #1154's tools
    against this one's): binary check 48/48 → 48/48, verified 121,767 → 121,767, left out of the
    region 1 → 1, tests the same as stock's on all 9 both ways, validated 110,220 → 111,476
    (90.5 → 91.5 %, up on every crate), byte-identical to stock 92,018 → 92,975 (75.6 → 76.4 %).
    Without #1154 crypto-bigint's test executables failed `lean-link`: two validated `rand`
    functions whose folded panic block held the only references to their unit's `.data.rel.ro`.
* **Removed block parameters (`shape:params`, `jump`/`brif`/`br_table arity`)** (agent
  MidendNext1; classification #1119 issuecomment-7074691069: 2,250 pairs). `ConstPhi.run` (what
  the backend compiles, and the `f` every check starts from) keeps a parameter Cranelift's
  `remove_constant_phis` removes in two cases: in a function with a `try_call` when the removal
  lowers the fresh value (`cpOk`'s backend condition: the windows where `try_call` results are
  bound; 1,025 pairs + 257 after the fold prep), and when `Opt.check` rejects `f` because it
  resolves no signature declaration (`call_indirect` with results; 870 pairs, not covered: the
  proof-side `Wf` reads result types without them).
  - Compiler side (`FV/Opt/MidValFold.lean`): `phiOk f sol` is `ConstPhi.cpOk` without its last
    two conjuncts (the result's well-formedness and that fresh-value condition); `phiPre f`
    applies `ConstPhi.solve f` when `phiOk` accepts it. `foldPre f bs = ConstPhi.run (foldBr
    (divPre (phiPre f) bs) bs)`: the parameters go first, as in Cranelift, where the removal runs
    before the mid-end (removing them after the folds instead accepted 194 fewer pairs). `checkC`
    requests the entry block alone when no block is to be folded or divided, so the re-check
    runs `foldPre` (`checkCertC`'s fold requests, unchanged).
  - Proof (`FV/Opt/Proof/MidValPhi.lean`): **`phiOk_facts`** (the facts `ConstPhi.CpFacts` the
    proof of `ConstPhi.cpOk_simU` uses, from `phiOk`), **`phiOk_simU : phiOk f sol = true →
    FunSimU f (ConstPhi.apply f sol)`** (that proof: the two sides' fresh values are never
    compared, results and payloads are bound at each side's own one), **`phiPre_simU`**;
    `foldPre_simU` (same statement) now starts with `phiPre_simU`.
  - Witnesses (`FVTest/Opt/MidValPhiWitness.lean`): a `try_call` function whose `block3(v3)`
    only receives `v0`, kept by `ConstPhi.run` and removed by `phiPre` (`try_params`), accepted
    against Cranelift's `g` and rejected without the prep; negative: a parameter receiving two
    values is not removed (`two_phiPre`), `phiOk` rejects the solution naming one of them
    (`two_phiOk_wrong`), and the pair against a `g` returning that value is rejected and no
    simulation, so every certificate with every hint list is rejected (`two_rejected`); three
    real pairs (num_bigint, dissimilar, criterion), each rejected by `checkC0`, `checkCertC`
    decided, simulation and program refinement.
  - Measured (2026-11-22, the shared corpus `~/clifv/shared/midval-corpus` on clifv-remote,
    `midval-check --cert --cond`, main 8e750ac2f's binary against this one): 112,950 → 114,082
    (+1,132), 0 lost, every accepted pair re-checks `ok`.
* **Unsigned comparisons with 0 in the fold constants (`rewrite:domtree`, `rewrite:blocks`)**
  (agent MidendNext1). Cranelift's mid-end folds `icmp ult x, 0` and `icmp ugt 0, x` to 0 and
  `icmp uge x, 0` and `icmp ule 0, x` to 1 whatever `x` is, and then the branch on them (1,046 of
  the 2,000 branch-fold rejections: 435 `rewrite:domtree`, the other target still reachable; 611
  `rewrite:blocks`).
  - Compiler side: `zeroCmp K i` gives those constants when the operand compared with has the
    constant 0 of the compared type in `K`; `constEval K i` uses it when the instruction is not
    evaluated from constants. `kOk` checks the table as before.
  - Proof (`FV/Opt/Proof/MidValFold.lean`): **`zeroCmp_sound`** (in a frame where the zero
    operand holds its constant or nothing, an `icmp` that evaluates gives `zeroCmp`'s value:
    `icmp_ult_zero`, `icmp_uge_zero`, `icmp_ule_zero`, `icmp_ugt_zero`), `zeroCmp_pure`;
    `constEval_sound` and `constEval_pure` (same statements) use them, so `foldBr_simU`,
    `divPre_simU` and `foldPre_simU` are unchanged.
  - Witnesses (`FVTest/Opt/MidValZeroWitness.lean`): the four forms against the `jump` Cranelift
    leaves, accepted and rejected without the rule; negative: `icmp ugt x, 0`, `icmp ult 0, x`
    and `icmp ult x, 1` are not folded and their pairs rejected, `icmp ugt x, 0` against a `jump`
    is no simulation, so every certificate with every hint list is rejected (`ugt_rejected`);
    three real pairs (toml and `char::is_whitespace`: `icmp ule 0, x`, `rewrite:domtree`;
    serde_core: `icmp ult x, 0`, `rewrite:blocks`).
  - Measured (the same corpus and command): 114,082 → 114,829 (+747), 0 lost, every accepted
    pair re-checks `ok`; both rules together 112,950 → 114,829 (+1,879, 92.7 % → 94.2 %).
  - Both rules, `cargo fv test --release --lean-link --verified` on the 9 crates (2026-11-22,
    clifv-remote, main 8e750ac2f's tools against this one's): binary check 48/48 → 48/48,
    verified 121,767 → 121,767, left out of the region 1 → 1, tests the same as stock's on all 9
    both ways, validated 111,476 → 113,187 (91.5 → 93.0 %; up on 8 crates, num-traits unchanged),
    byte-identical to stock 93,039 → 93,799 (76.4 → 77.0 %).
* **Removed block parameters in functions with a `call_indirect`** (agent MidendNext2; the 870
  pairs the removed-block-parameters bullet left: `Opt.check` gives a `call_indirect` no result
  types, so `Opt.Wf` holds only for functions without one, `Opt.Wf.noCI`).
  - Compiler side (`FV/Opt/MidValFold.lean`): `phiOkM f sol` is `phiOk` with the validator's
    `wfCheck` in place of `Opt.check` (`call_indirect` result types from the function's signature
    declarations, `sigDeclOf`; `bitcast` as `Clif.evalInst` types it); `phiPre f` applies the
    solution when `phiOk f sol || phiOkM f sol`. `ConstPhi.run`, `cpOk` and `phiOk` are unchanged.
  - Proof (`FV/Opt/Proof/MidValPhiM.lean`; new names, nothing on main restated): `CpFactsM` is
    `ConstPhi.CpFacts` with `WfM` in place of `Wf`; **`phiOkM_facts`**; the simulation of
    `FV/Opt/Proof/ConstPhiSim.lean`/`ConstPhiSimU.lean` (the relation `ConstPhi.CR`, unchanged)
    from `CpFactsM`, through the `WfM` lemmas of `FV/Opt/Proof/MidValWf.lean` (`…M` names), plus
    the `call_indirect` step `Wf` made vacuous: **`CRel.ciM`** (the same signature, the renamed
    callee and arguments read the same values, `ciArgs_rename`; the results bound alike, their
    types from the signature declarations, `WfM.inv_results`), **`CR.isSimWUM`**;
    **`phiOkM_simU : phiOkM f sol = true → FunSimU f (ConstPhi.apply f sol)`**. `phiPre_simU`
    (same statement) takes either branch.
  - Witnesses (`FVTest/Opt/MidValPhiMWitness.lean`): `block1(v2)` receiving only a
    `call_indirect` result: `phiOk` rejects the solution, `phiOkM` accepts it, `phiPre` removes
    the parameter, the pair against Cranelift's `g` accepted and rejected without the prep;
    negative: a parameter receiving two values in a function with a `call_indirect` is not removed,
    `phiOkM` rejects the solution naming one of them, and the pair against a `g` returning the
    other is rejected and no simulation, so every certificate with every hint list is rejected
    (`twoM_rejected`); three real pairs (crypto-bigint's proptest, serde_json's toml_parser,
    memchr), each rejected by `checkC0`, `checkCertC` decided, simulation and program refinement.
  - Measured (2026-11-22, the shared corpus, `midval-check --cert --cond`, main 5559412f9's
    checker against this one): 114,829 → 115,674 (+845, 94.2 % → 94.9 %), 0 lost, every accepted
    pair re-checks `ok`; gained from `shape:params` 702, `jump` arity 103, `brif` arity 33,
    `rewrite:domtree` 7.
    `cargo fv test --release --lean-link --verified` on the 9 crates (2026-11-22, clifv-remote,
    #1160's run against this one's tools): binary check 48/48 → 48/48, verified 121,767 → 121,767,
    left out of the region 1 → 1, tests the same as stock's on all 9 both ways, validated
    113,187 → 114,001 (93.0 → 93.6 %; up on 8 crates, num-traits unchanged), byte-identical to
    stock 93,799 → 94,442 (77.0 → 77.6 %).
* **The `rewrite:operand` tail: swapped unit comparisons, parameters kept after the folds,
  family 5** (agent MidendNext3; classification of the 3,662 blocking `rewrite:operand`
  failures: #1119 issuecomment-7165335641). Two of the largest groups were mismatches in the
  validator itself, not new rewrites:
  - **Swapped unit comparisons** (542 pairs). The normaliser applies one rule per node: `f`'s
    `icmp ult 0, x` became `icmp ugt x, 0` (`icmpSwap`), while the branch condition that
    `condPrep` rebuilds on `g` (`icmp ugt c, 0`, family 3) became `icmp ne c, 0` (`icmpUnit`), so
    the re-check with the hints failed. `icmpSwapUnit` (tried first in `algStep2`): `icmp cc ty
    k x` with `k` a constant whose swap is one of `icmpUnit`'s forms (`icmp ult 0, x`, `uge 0,
    x`, `ugt 1, x`, `ule 1, x`) is `icmpUnit`'s result for the swap. Proof `ns_icmpSwapUnit`
    (`ns_icmpUnit` and `intcc_swap`), `ruleSound_algStep2` (same statement).
  - **Parameters kept after the folds** (418 pairs). `foldPre f bs` ends with `ConstPhi.run`,
    which also removes a block parameter that receives one value only once a folded edge is gone;
    Cranelift removes constant phis only before its mid-end and keeps it (`jump` arity,
    `param ≠ iconst`). `foldPreK f bs` is `foldPre` with `Opt.removeUnreachable` (under
    `freshOkB`, as in `ConstPhi.runCore`) in place of that `ConstPhi.run`; `checkCertC` with fold
    requests accepts `checkCert (foldPre f bs) … || checkCert (foldPreK f bs) …`, and `checkC`/
    `emitC` try `foldPreK` when `foldPre`'s copy is rejected (verdicts on `foldPre` unchanged).
    Proof `foldPreK_simU : FunSimU f (foldPreK f bs)` (`phiPre_simU`, `divPre_simU`,
    `foldBr_simU`, `removeUnreachable_simU`); `check_soundC_norm`/`check_soundC_normT` take
    either copy, `check_soundC` and everything built on it keep their statements.
  - **Family 5** (`fam5Step`, the last step of `Norm.base`; `FV/Opt/Proof/MidValNormFam5.lean`),
    after Cranelift 0.135.0's `opts/arithmetic.isle` and `opts/extends.isle`: `addNeg`, `iadd ty
    a (ineg ty y)` (either order) is `isub ty a y` (188 pairs); `mulNeg`, `imul ty (ineg ty x) k`
    with `k` a constant is `imul ty x (-k)`, the constant interned first (`fam5Aux`; 152 pairs);
    `redRed` (typed), `ireduce ty (ireduce ty2 x)` with `x` of static type `xt`, `ty` narrower
    than `ty2` narrower than `xt`, is `ireduce ty x` (74 pairs). None drops an operand, so a side
    has a value exactly when the other has one. Proofs `ns_addNeg`, `ns_mulNeg`,
    `ruleSoundT_redRed`, `ruleSoundT_fam5Step`; `normSoundT_base`, `normSoundT_narrowN` and
    `normSoundT_stdT` keep their statements and move to that file.
  - Not covered, with the reason: `(x + y) - x = y`, `(x + k) - x = k` (309 pairs) and `x * 0 = 0`
    (74) drop an operand, and `NormSoundT` quantifies over frames where that operand has no value
    (then the node has none, the result has one): they need a definedness premise next to
    `NormSoundT`, which does not exist yet (prototype: +499 pairs). `icmp eq/ne (x + k), c = icmp
    eq/ne x, c - k` (155) turns family 3's `icmp ne (x + k), 0` wrappers into `icmp ne x, -k`,
    which `condChain` does not recognise (prototype: +115, 5 pairs lost). Shifts (311), masks and
    bit tricks (426), `select` to `umin`/`umax` (42) and the rest: smaller shapes each.
  - Witnesses (`FVTest/Opt/MidValFam5Witness.lean`): `x + (-y)` against `x - y`, `(-x) * 3`
    against `x * (-3)`, `ireduce.i16 (ireduce.i32 x)` against `ireduce.i16 x`, `brif (icmp ult 0,
    x)` against `brif x`, and a `block3(v3)` whose second incoming value goes with the folded
    branch against Cranelift's `g` keeping the parameter, each accepted and rejected by main's
    checker (`normPrev`: main's normaliser; `checkC0` on `foldPre`'s copy); negative: `x + (-y)`
    against `y - x`, `(-x) * 3` against `x * 3`, the inner truncation dropped, `icmp ult 1, x`
    against `brif x`, and `g` passing the folded-away value, each rejected and no simulation, so
    every certificate (with every hint list) is rejected; `redRed` is no normaliser sound in every
    frame (`redRed_not_normSound`: a parameter declared `i64` holding an `i32`); five real pairs
    of crypto-bigint's test build (criterion_plot, criterion ×3, crossbeam_utils), each rejected
    by main's checker, `checkCertC` decided, simulation and program refinement.
  - Measured (2026-11-25, the shared corpus, `midval-check --cert --cond`, main 7d58edddc's
    checker against this one's): 115,674 → 117,082 (+1,408, 94.9 % → 96.1 %), 0 lost, every
    accepted pair re-checks `ok`; by group of the gained pairs: swapped unit comparisons 533,
    parameters kept 388, `addNeg` 185, `mulNeg` 152, `redRed` 114, other 36 (by the blocking
    reason under main's checker; one pair can need two of them).
    `cargo fv test --release --lean-link --verified` on the 9 crates (2026-11-25, clifv-remote,
    main 7d58edddc's tools against this one's): binary check 48/48 → 48/48, verified 121,767 →
    121,767, left out of the region 1 → 1, tests the same as stock's on all 9 both ways, validated
    114,001 → 115,246 (93.6 → 94.6 %; up on 7 crates, blake2 and num-traits unchanged),
    byte-identical to stock 94,442 → 95,064 (77.6 → 78.1 %); `cargo fv test` wall summed 4,676 →
    4,498 s. Per crate (main → this one):

    | crate | validated | byte-identical to stock | functions |
    |---|---|---|---|
    | blake2 0.11.0 | 1,072 → 1,072 | 1,031 → 1,031 | 1,298 |
    | crypto-bigint 0.7.11 | 40,314 → 40,739 | 34,549 → 34,770 | 43,170 |
    | itoa 1.0.19 | 14,894 → 15,108 | 12,292 → 12,400 | 15,874 |
    | memchr 2.8.3 | 4,753 → 4,867 | 3,929 → 3,977 | 5,051 |
    | num-traits 0.2.19 | 1,547 → 1,547 | 1,399 → 1,399 | 1,701 |
    | ryu 1.0.23 | 16,198 → 16,416 | 13,451 → 13,562 | 17,232 |
    | semver 1.0.28 | 15,410 → 15,624 | 12,756 → 12,864 | 16,397 |
    | serde_json 1.0.154 | 18,496 → 18,555 | 13,760 → 13,785 | 19,479 |
    | sha3 0.12.0 | 1,317 → 1,318 | 1,275 → 1,276 | 1,565 |
    | **total** | 114,001 → 115,246 | 94,442 → 95,064 | 121,767 |
* **`symbol_value` placement (`placement:symbol_value`, `placement:func_addr`): the hoisting mode
  at link level** (agents SymHoist1, SymHoist2; plan #1119 issuecomment-7178693360). Cranelift's
  loop-invariant code motion moves a `symbol_value` (also `tls_value`, `func_addr`: pure, no
  operands) out of a loop into its preheader, so `g` evaluates it on paths where `f` leaves the
  loop first. `Clif.run` is `stuck` on a symbol the image lacks (`mem.symbols`), so for such pairs
  `FunSimMU f g`, which holds for every symbol table, is false: `neg_symhoist`
  (`FVTest/Opt/MidValNegWitness.lean`, `sh_not_sim`, `sh_rejected`), and `checkCertC` keeps
  rejecting them. The hoisting mode relates them at every symbol table where the compared copy of
  `f`'s global values resolve; only `link-check` and `lean-link` hold the executable's table, so
  the decision is split:
  - **Per function, no table** (`FV/Opt/MidValSyms.lean`, compiler side): `checkC`/`emitC` with
    `hoist := true` also try the fold, division and block-parameter prep; `symsCopy f g cert
    hints` is the hoisting mode of `checkCertC`, the copy of `f` (`f`, `foldPre f bs` or `foldPreK
    f bs`) that `checkCertSyms` accepts `g` against; `checkCertSymsAt syms …` adds that copy's
    `globalsResolve` at `syms`. `checkCertSymsC` and `check_soundSyms` are unchanged.
  - **Soundness** (`FV/Opt/Proof/MidValSymsSim.lean`): `symsCopy_sound : symsCopy f g cert hints =
    some f' → globalsResolve f' syms = true → FunSimMUAt syms f g`, then `checkCertSymsAt_sound`,
    `checkedSymsAt_simMUAt` (through `ConstPhi.run`); `runLoopX_refinesSRMUAt_depth`
    (`FV/Opt/Proof/SemSimMUDepth.lean`, from pointwise `FunsSimMUAt syms`), of which
    `runLoopX_refinesSRMU_depth` is now a corollary (proof-only change; its text is unchanged).
  - **The link-level decision** (`FV/Link/MidPairSyms.lean`): `Link.hoistCopy f g` (`emitC
    (hoist := true)` and `symsCopy` on the pair `Link.midPairB` takes), `Link.midPairSymsB syms f
    g` (`midPairB f g`, or `hoistCopy f g = some f'` with `globalsResolve f' syms`),
    `Link.midValidatedSymsB syms fs gs` (pointwise), and `midPairSymsB_sound`,
    `midValidatedSymsB_sound` (then `Opt.FunsSimMUAt syms fs gs`). Program level:
    `Link.midProgAt`, `midProgAt_depth`, `midProgAt_sim`, `midEntry_srMUAt`
    (`FV/Link/MidProgSyms.lean`, `FunsSimMUAt` and `cs.mem.symbols = syms`); per function
    `E2E.midval_entrySyms`.
  - **Tools**: when the pair fails `checkCertC`/`midPairB`, `lean-backend --midval-opt` requires
    `midPairB || (Link.hoistCopy …).isSome` on both pairs the tools re-decide (link-check's, after
    the `i128` legalisation, and lean-link's raw dumps; with link-check's pair alone, 3
    crypto-bigint functions whose raw pair the hoisting mode rejects were left out of lean-link's
    region), compiles `g` under the same conditions and prints `midval:
    validated at link level (…)`; the theorem it names is `g`'s own, about the optimised function
    (`FVTest.Backend.FnVerdict.midvalSymsVerdict`): it makes no claim about the unoptimised
    function, which only `link-check` (`…_midS`) and `lean-link` (`…MidS`) make. `cargo fv`
    reports the outcome `validated-link` (bundled like `validated`, with `src_dump`; counter
    `midval_validated_link`). `link-check` takes `midPairB || hoistCopy` as the per-function
    check, checks the copy's `globalsResolve` at each pruning round's symbol table (a failing
    function is pruned with its callers), and when the pruned program has a hoisted function
    decides `Link.midValidatedSymsB (fun n => I.syms.lookup n)` and names the `_midS` siblings of
    the six `_mid` binary theorems (`FV/E2E/MidValExecProvenSyms.lean`). `lean-link --verified`
    keeps hoisted pairs in the region, decides `midValidatedSymsB` at the route input's symbol
    table and names the `…MidS` siblings of the 18 `…Mid` route theorems
    (`FV/Link/MidSourceRoutesSyms.lean`) and of the 2 `…TBMid` theorems
    (`FV/Link/MidSourceTBSyms.lean`); when that decision fails it names no theorem about the
    unoptimised dumps.
  - **Witnesses**: `FVTest/Link/MidSymsWitness.lean` (a real proptest pair of crypto-bigint and a
    sha3 pair accepted only through the fold prep: `real_simAt`, `real_midProgAt`; at a table
    without their names `midPairSymsB` rejects both; `neg_symhoist` rejected by
    `checkCertSymsAt` at the empty memory's table for every certificate, `sh_symsAt_rejected`),
    `FVTest/Link/MidSourceSymsWitness.lean` (`Link.MidSourceWitness.correct_sourceMidS_applies`,
    `E2E.MidSourceTBWitness.correct_sourceTBMidS_applies`); audit `scripts/audit/midsource.lean`.
  - Measured (2026-11-26, the shared corpus, main b525cc3db's `midval-check --cert --cond`
    against this one's `--cert --cond --hoist`): 117,082 → 118,210 (+1,128, 96.1 % → 97.0 %), 0
    lost, every accepted pair re-checks; by main's reason: `placement:symbol_value` 1,001,
    `rewrite:operand` 63, `placement:func_addr` 56, `rewrite:domtree` 8 (sum 1,128). Every one of
    the 1,128, in each of the four groups (the 71 `rewrite:operand`/`rewrite:domtree` pairs
    included), has an accepted copy whose global values resolve at the table of only the names `g`
    itself references (`midval-check`'s `resolves` column, checked per pair).
    `cargo fv test --release` on the 9 crates (2026-11-26, clifv-remote, main b525cc3db's tools
    against this one's), in plain mode and with `--lean-link --verified`: binary check 48/48 →
    48/48 both ways, verified 121,767 → 121,767, left out of the region 0 → 0 (plain) and 1 → 1
    (`--lean-link --verified`), tests the same as stock's on all 9 both ways, validated 115,246 →
    116,352 (94.6 → 95.6 %: 115,246 per function, `validated`, and 1,106 at link level,
    `validated-link`; up on 8 crates, num-traits unchanged), byte-identical to stock 95,064 →
    95,137 (78.1 % both); `cargo fv test` wall summed 3,541 → 3,517 s (plain) and 4,065 →
    4,118 s (`--lean-link --verified`). Of the 48 executables, link-check names a `_midS`
    theorem for 29 (plain) and 35 (`--lean-link --verified`), the `_mid` one for the others;
    lean-link names `…MidS` source theorems for 29 (13 `Link.ReturnPinCompilerWith.attempt_correct_source{,_peak}MidS`,
    16 `Link.SemanticCompilerWith.attemptT_correct_source{,_peak}MidS`), `…Mid` for 13, and no
    source theorem for 6 (as on main). No premise failed: no function failed `globalsResolve` at
    a pruning round, `midValidatedSymsB` held wherever it was decided, and lean-link named a
    theorem about the unoptimised dumps for every executable it did on main. Per crate
    (validated, of which at link level; byte-identical to stock):

    | crate | validated (main → this one; link level) | byte-identical to stock | functions |
    |---|---|---|---|
    | blake2 0.11.0 | 1,072 → 1,282 (210) | 1,031 → 1,031 | 1,298 |
    | crypto-bigint 0.7.11 | 40,739 → 40,970 (231) | 34,770 → 34,787 | 43,170 |
    | itoa 1.0.19 | 15,108 → 15,193 (85) | 12,400 → 12,412 | 15,874 |
    | memchr 2.8.3 | 4,867 → 4,877 (10) | 3,977 → 3,977 | 5,051 |
    | num-traits 0.2.19 | 1,547 → 1,547 (0) | 1,399 → 1,399 | 1,701 |
    | ryu 1.0.23 | 16,416 → 16,505 (89) | 13,562 → 13,572 | 17,232 |
    | semver 1.0.28 | 15,624 → 15,712 (88) | 12,864 → 12,874 | 16,397 |
    | serde_json 1.0.154 | 18,555 → 18,726 (171) | 13,785 → 13,809 | 19,479 |
    | sha3 0.12.0 | 1,318 → 1,540 (222) | 1,276 → 1,276 | 1,565 |
    | **total** | 115,246 → 116,352 (1,106) | 95,064 → 95,137 | 121,767 |
* **Division by a constant with magic numbers (`skeleton-removed div`)** (agents MagicDiv1,
  MagicDiv2). Cranelift's mid-end replaces a `udiv`/`urem` by a constant `d` that is neither 0, 1
  nor a power of two, at width 32 or 64, by a multiply-high and shifts, and an `sdiv`/`srem` whose
  `|d|` is neither 0, 1 nor a power of two by a signed multiply-high, a sign correction and shifts
  (`opts/arithmetic.isle`, `prelude_opt.isle`'s `apply_div_const_magic_{u,s}{32,64}`,
  `opts/div_const.rs`'s `magic_u32`/`magic_u64`/`magic_s32`/`magic_s64`). `magicPre` emits the
  sequence of 0.136.1 (the version the backend follows); 0.135.0, the version the pinned
  nightly's cg_clif links and every corpus pair comes from, has the same text in `div_const.rs`,
  in the division rules of `arithmetic.isle` and in `prelude_opt.isle`'s `apply_div_const_magic_*`
  (`diff` of the two crates' sources: the changes in those files are other rules and
  constructors), so the sequences are the same. On main 504 pairs were still rejected first on
  `skeleton-removed div`; the unsigned sequences accept 463 of them, the signed ones 11 more.
  - Compiler side (`FV/Opt/MidValFold.lean`): `magicPre f bs`, when `kOk f K` (the fold's
    constants) and `refsOk f` (`f` reads only values below its fresh value; moved here from
    `MidValCond.lean`, the same text), rewrites in the blocks `bs` a division `v = op x, y` whose
    divisor `y` has such a constant `d` of the division's type (`magicRw`) into Cranelift's
    statements (`uQuot`/`magicStmts` unsigned, `sQuot`/`magicStmtsS` signed: `umulhi`/`smulhi`
    by the magic number, the add step or the sign correction `sFix`, the shifts; a remainder is
    then `x - q * y`); the shift by 0, which Cranelift's own rules remove, is left out. The magic
    numbers are `Isle.Opt.Rust.magicU`/`magicS`, the ports of Cranelift's `magic_*` functions the
    ISLE interpreter already runs. The new values are numbered from `f.freshValue` on, so the
    rewritten function's fresh value may grow. `foldPre f bs = ConstPhi.run (foldBr (magicPre
    (divPre (phiPre f) bs) bs) bs)`, and `foldPreK` the same way; the requests are unchanged.
    Divisor 0, 1, a power of two (left to `divPre`, or `sdiv` by `2^k`, not covered) and widths 8
    and 16 are left alone.
  - Entry: unchanged (`checkCertC`'s re-check); no theorem statement and no E2E theorem name
    changes. `foldPre_simU` and `foldPreK_simU` moved from `MidValDiv.lean` to `MidValMagic.lean`
    with byte-identical statements and doc comments (their proofs add `magicPre_simU`).
  - Proof (`FV/Opt/Proof/MidValMagic.lean`): **`magicPre_simU : FunSimU f (magicPre f bs)`**.
    The arithmetic is the ISLE rules' (`FV/Opt/Proof/RuleInfraDivConst.lean`: `magicU_spec`,
    `udiv_magic_noadd`, `udiv_magic_add`, `urem_of_udiv`; `magicS_spec` and the `sdc_*` lemmas of
    `RuleInfraDivSigned.lean`), stated in the validator's operations (`magic_noadd0`, `magic_noadd`,
    `magic_add1`, `magic_add`, `urem_of_quot`, `sQuot_run`); `magicStmts_run`/`magicStmtsS_run`
    put the division's value in its result and write only values from `n` on. The frame relation
    `MagR`: the same point of a block of `f`, the rewritten rest of the body (`BodyRelM`),
    registers agreeing below `f.freshValue`, the same slots and terminator, `KInv`; the windows of
    `try_call` results and handler payloads through `IsSimWU` (`MagR.isSimWU`, `magicFn_simU`).
  - Witnesses (`FVTest/Opt/MidValMagicWitness.lean`): `magicU`/`magicS` give Cranelift's own test
    vectors (`magic_u32(7)`, `magic_u32(10)`, `magic_u64(7)`, `magic_u64(10)`, `magic_s32(7)`,
    `magic_s64(7)`); hand-made `udiv`/`urem`/`sdiv`/`srem` pairs accepted and rejected without the
    rewrite; negative: a multiplier one too small and the signed sequence without its sign
    correction are no simulation, so every certificate with every hint list is rejected
    (`low_rejected`, `nofix_rejected`), `sdiv` by 8, divisor 0, a power of two and width 8 are
    left alone (`*_not_rewritten`); seven real pairs of the corpus (semver, serde_json and
    crypto-bigint builds: `real_magic_*.clif`), each rejected by `checkC0`, `checkCertC` decided, and
    the simulation. Audit: `scripts/audit/midval.lean` (1,166 theorems, standard axioms,
    `native_decide` only in the marked witnesses).
  - Measured (2026-11-26, the shared corpus, main b63bf2f98's `midval-check --cert --cond
    --hoist` against this one's): 118,210 → 118,813 (+603, 97.0 % → 97.5 %), 0 lost, every
    accepted pair re-checks `ok`; by main's reason: `skeleton-removed div` 474,
    `rewrite:operand` 119, `rewrite:blocks` 10; per crate crypto-bigint 265, ryu 87, itoa 86,
    semver 84, serde_json 76, memchr 5. `skeleton-removed div` pairs 504 → 30 (`sdiv` by `2^k`,
    unsigned powers of two `divPre` has no gap values for, divisors that are no direct `iconst`,
    and pairs with another rejection after the division).
    `cargo fv test --release` on the 9 crates (2026-11-26, clifv-remote, main b63bf2f98's tools
    against this one's), in plain mode and with `--lean-link --verified`: binary check 48/48 →
    48/48 both ways, verified 121,767 → 121,767, left out of the region 0 → 0 (plain) and 1 → 1
    (`--lean-link --verified`), tests the same as stock's on all 9 both ways, validated 116,352 →
    116,928 (95.6 → 96.0 %; per function 115,246 → 115,820, at link level 1,106 → 1,108; up on 6
    crates, blake2, num-traits and sha3 unchanged), byte-identical to stock 95,137 → 95,499
    (78.1 → 78.4 %, the same in both modes); `cargo fv test` wall summed 3,700 → 3,670 s (plain)
    and 4,500 → 3,998 s (`--lean-link --verified`; main's runs overlapped this one's full gate,
    this one's ran alone). link-check names the same theorems as on main (a `_midS` one for 29
    executables in plain mode and 35 with `--lean-link --verified`), lean-link `…MidS` source
    theorems for 29 executables as on main; no `globalsResolve` or `midValidatedSymsB` failure.
    Why the validated functions still differ from stock (ParityGap1's classification, #1119
    issuecomment-7199047886): per function 17,285 of 20,424 differ only by the 0.135.0 → 0.136.1
    gap and 2,779 by our backend; at link level 678 of 1,035 and 357 (225 of them #550 frame
    layout first, 28 a dead `f64const` we load from the literal pool, #1181).
* **Family 6: shifts and bitwise constants** (agent MidendNext5; recount and choice #1119
  issuecomment-7200665739). On main 3,066 pairs were rejected. By blocking family, measured with
  a build of main's checker that only reports more (same verdicts): an operand long tail with no
  shape above 140 pairs (913), branches Cranelift folds on conditions `foldPre` cannot evaluate
  (592; 424 where the prep gets no further, nearly all constants forwarded from a store to a
  stack slot), masks and bit tricks (424), operand-dropping `(x + y) - x` (398), shifts (252),
  and smaller ones. This family takes the shapes around shifts and masks that keep their
  operands, after Cranelift 0.135.0's `opts/shifts.isle` and `opts/cprop.isle`:
  - Compiler side (`FV/Opt/MidVal.lean`): `fam6Mul`, the first step of `Norm.base` (`Norm.alg`
    turns `imul x 2^s` into `ishl x s` and the result is not normalised again): `imul ty a 2^s`
    and `iadd ty a a` (`mulShAmt`) with `a` a shift by a constant are the shift of `a` by `s`
    (`shlPlan`): `(y << k) << s` is `y << (k mod w + s)` below the width, `(y >> s) << s`
    (`ushr`, `sshr`) is `y & (-1 << s)` at a width of at most 64. `fam6Step`, after family 5:
    `shAmt` (typed), a shift or rotation amount given as an `uextend`/`sextend` of a narrower term
    or an `ireduce` of a wider term of at most 64 bits is that term; `reStep`, `op (op x k1) k2`
    is `op x (k1 op k2)` for `band`, `bor`, `bxor`, `imul`, and `imul (ishl x k) c` is `imul x
    (c << k)`. In `narrowStep`, `narrowId`: the narrowed node with a neutral constant
    (`ireduce.i8 (band.i16 x 255)` becomes `band.i8 (ireduce.i8 x) -1`) is the other term. The
    new constants are interned first (`fam6Aux`).
  - Proof (`FV/Opt/Proof/MidValNormFam6.lean`): `ruleSound_fam6Mul` (`mulShAmt_val`,
    `shlPlan_val`: `BitVec.shiftLeft_add`, `BitVec.shiftLeft_ushiftRight`,
    `sshiftRight_shiftLeft`), `ruleSoundT_shAmt` (an amount counts modulo the width, which
    divides `2^8`, `shiftAmt_of_low8`; extensions and truncations to at least 8 bits keep the low
    8 bits, `low8_setWidth`, `low8_signExtend`; the typing makes the extension have a value
    exactly when the term has one), `ruleSound_reStep` (`reOp_spec`, `rePlan_val`),
    `ruleSoundT_fam6Step`; `narrowId_val` and the extended `ruleSoundT_narrowStep` in
    `MidValNormFam4.lean` (the narrowed terms stand for `ireduce ty`, so they need no static
    type). `normSoundT_base`, `normSoundT_narrowN` and `normSoundT_stdT` keep their statements and
    move from `MidValNormFam5.lean` to that file. No theorem statement changes.
  - Not taken (the reasons): the folds on forwarded constants need a prep pass with a memory
    invariant (a store, then a load, of a constant) and its own simulation; the operand-dropping
    rewrites need a definedness premise next to `NormSoundT`. A shift of a shift on the shift
    instructions themselves and Cranelift's `bor (band x k) ~k = bor x ~k` gained no pair in the
    prototype and are left out.
  - Witnesses (`FVTest/Opt/MidValFam6Witness.lean`): `(x >> 3) * 8` against `x & -8`, `(x * 4) *
    8` against `x << 5`, `x >> uextend y` against `x >> y`, `(x & 255) & 15` against `x & 15`,
    `(x << 3) * 5` against `x * 40`, `ireduce.i8 (x & 255)` against `ireduce.i8 x`, each accepted
    and rejected with main's normaliser (`normPrev`); negative: a wrong mask, a wrong amount,
    `sshr` for `ushr`, a wrong constant, a wrong product, the mask 127, each rejected and no
    simulation, so every certificate is rejected; `shAmt` is no normaliser sound in every frame
    (`shAmt_not_normSound`: a parameter declared `i64` holding an `i128`); five real pairs of the
    corpus (crypto-bigint ×3, semver's regex_automata and regex_syntax), each rejected by main's
    `checkC` (`checkCPrev`), `checkCertC` decided, and the simulation. Audit:
    `scripts/audit/midval.lean` (1,247 theorems, standard axioms, `native_decide` only in the
    marked witnesses).
  - Measured (2026-11-26, the shared corpus, main d2095b5c6's `midval-check --cert --cond --hoist`
    against this one's): 118,813 → 119,273 (+460, 97.5 % → 97.9 %), 0 lost, every accepted pair
    re-checks `ok`. Removing one rule at a time from a prototype with the same verdicts: `fam6Mul`
    139, `reStep`'s reassociation 132, `narrowId` 122, `shAmt` 72, `imul (ishl x k) c` 38 (a pair
    can need two).
    `cargo fv test --release` on the 9 crates (2026-11-26, clifv-remote, main d2095b5c6's tools,
    run on a351952f6 whose tree differs only in docs, against this one's), in plain mode and with
    `--lean-link --verified`: binary check 48/48 → 48/48 both ways, verified 121,767 → 121,767,
    left out of the region 0 → 0 (plain) and 1 → 1 (`--lean-link --verified`), tests the same as
    stock's on all 9 both ways, validated 116,928 → 117,356 (96.0 → 96.4 %; per function 115,820
    → 116,246, at link level 1,108 → 1,110; up on 8 crates, num-traits unchanged), byte-identical
    to stock 95,499 → 95,871 (78.4 → 78.7 %, the same in both modes); `cargo fv test` wall summed
    3,670 → 3,759 s (plain) and 3,998 → 4,377 s (`--lean-link --verified`; this one's plain runs
    overlapped its full gate, so the wall times are no comparison).
* **Family 7: operand-dropping rewrites** (agent MidendNext7; recount and choice #1119
  issuecomment-7204786044). On main 6e0245fcb 2,606 pairs were rejected; by first blocking family
  (MidendNext5's explain build with family 6, the same verdicts as main): the operand long tail
  (979), operand-dropping `(x + y) - x` (502), branches folded on conditions `foldPre` cannot
  evaluate (434; 424 where the prep gets no further, the condition's leaves a load and constants
  in 354), masks and bit tricks (141), and smaller ones. This family takes the rewrites that drop
  an operand, after Cranelift 0.135.0's `opts/arithmetic.isle` and `opts/cprop.isle`:
  - Compiler side (`FV/Opt/MidVal.lean`): `dropStep`, the last step of the new default normaliser
    `Norm.stdD f = Norm.orElse (Norm.stdT f) (Norm.guard (dropStep (atomTy f)))` (only where no
    other rule applies; the defaults of `check`, `checkRun`, `emit`, `checkCert`,
    `checkCertSyms`, `checkCertC`, `checkCertSymsC`, `checkC0`, `checkC`, `emitC`, `symsCopy`,
    `checkCertSymsAt` move from `Norm.stdT f` to it): `subAdd`, `isub ty (iadd ty x y) x` is `y`
    and `isub ty (iadd ty x y) y` is `x`; `addSub`, `iadd ty (isub ty x y) y` and its commuted
    form are `x`; `absTyped`, `op ty x k` with `k` an absorbing constant of type `ty` (`x * 0`,
    `x & 0`, `x | -1`, `rAbsorb`) and `x` of static type `ty`, or the commuted form, is `k`.
    `midval-check --norm-t` runs the typed normaliser without family 7.
  - Proof: each rule drops an operand, so it is false as a `NormSoundT` rule: where the dropped
    operand has no value the node has none and the result has one (`dropStep_not_normSoundT`).
    New obligation `NormSoundD f norm` (`FV/Opt/Proof/MidValTerm.lean`): `NormSoundT`'s equation
    in the frames where moreover the node's operands have values; `NormSoundT.toD`. The
    simulation evaluates a normalised node only there: `f`'s pure statement (`TV_pureOkD`) and
    `g`'s pure prefix (`gStmtD`) have their operands among the available values, which hold
    values (`Inv`). `HypD` (`MidValRel.lean`) is `HypT` with `NormSoundD`, `HypT.toD`; every
    simulation lemma taking `HypT` is now proved under `HypD` (`…D`: `rel_pureD`, `gPre_runD`,
    `isSimMUD`, `entry_relD`, …), its `…T` form a corollary with the same statement;
    `check_sound_normD`, `check_soundSyms_normD`, `check_soundC_normD`, `symsCopy_soundD`. The rules
    (`FV/Opt/Proof/MidValNormDrop.lean`): `ruleSoundD_subAdd`, `ruleSoundD_addSub` (the operand
    `x + y` (`x - y`) has a value only when `x` and `y` hold values of type `ty`,
    `tmVal_bin_ops`; then `BitVec.add_sub_cancel`, `BitVec.sub_add_cancel`; no typing),
    `ruleSoundD_absTyped` (`x` has a value, of type `ty` by `tyAt_val`; `rAbsorb_spec`),
    `ruleSoundD_dropStep`, `normSoundD_stdD`. `check_sound`, `check_soundSyms`, `check_soundC`,
    `checkCertSymsAt_sound` and `Link.hoistCopy_sound` keep their statements (now about
    `Norm.stdD`) and are proved with `normSoundD_stdD`. No theorem statement changes.
  - Witnesses (`FVTest/Opt/MidValDropWitness.lean`): `(x + y) - x` against `y`, `(x - y) + y`
    against `x`, `x * 0` against `0`, `x | -1` against `-1`, each accepted and rejected with
    `Norm.stdT` (`*_prev_rejects`); negative: `x` for `y`, `y` for `x`, `x` for `0`, `0` for `-1`,
    each rejected and no simulation, so every certificate is rejected;
    `dropStep_not_normSoundT`; three real pairs of the corpus (serde_json's dissimilar, semver's
    criterion and memchr), each rejected by main's `checkC` (`checkCPrev`), `checkCertC` decided,
    and the simulation. Audit: `scripts/audit/midval.lean` (1,368 theorems, standard axioms,
    `native_decide` only in the marked witnesses).
  - Measured (2026-11-26, the shared corpus, main 6e0245fcb's `midval-check --cert --cond --hoist`
    against this one's): 119,273 → 119,833 (+560, 97.9 % → 98.3 %), 0 lost, every accepted pair
    re-checks `ok`; by main's first blocking family: operand-dropping 403, the operand tail 157
    (mostly `x + y * 0`). The folds on forwarded constants (434) are the largest family left; they
    need a prep pass with a memory invariant and its own simulation.
    `cargo fv test --release` on the 9 crates (2026-11-27, clifv-remote, main 6e0245fcb's code
    (MidendNext5's runs on 993916827, whose tree differs only in docs) against this one's
    a161e8d9f), in plain mode and with `--lean-link --verified`: binary check 48/48 → 48/48 both
    ways, verified 121,767 → 121,767, left out of the region 0 → 0 (plain) and 1 → 1
    (`--lean-link --verified`), tests the same as stock's on all 9 both ways, validated 117,356 →
    117,866 (96.4 → 96.8 %; per function 116,246 → 116,737, at link level 1,110 → 1,129; up on 7
    crates, blake2 and num-traits unchanged), byte-identical to stock 95,871 → 96,120 (78.7 →
    78.9 %, the same in both modes); `cargo fv test` wall summed 3,759 → 4,109 s (plain; this
    one's plain runs overlapped its full gate) and 4,377 → 4,419 s (`--lean-link --verified`).
* **Family A: branch folds through store-to-load forwarding** (agent StoreFold1; classification,
  prototype and choice #1119 issuecomment-7208256985). On main ccd4c6847, 2,046 pairs were
  rejected, 452 of them first for `rewrite:domtree`/`rewrite:blocks`: Cranelift folded a branch
  whose condition `foldPre` cannot evaluate. A script slices each folded condition back to its
  leaves and looks every load up in a model of Cranelift's `LastStores` (one region). It found:
  every load forwarded from a store in the same block to a stack slot, of a constant 251, of
  constants and stored values 103; forwarded across single-predecessor blocks 17; forwarded with
  parameter leaves 11; blocks removed only 22; a load compared with a load of the same field
  across a merge 6; loads the model does not forward past a store 17 or a call 10; no load
  (parameters, calls) 14. These are Rust locals that cg_clif spills to stack slots and reloads.
  - Compiler side (`FV/Opt/MidValFwd.lean`): `fwdRun f` (untrusted) walks `f` alone the way the
    checker walks `f`'s side (`checkBlock`: terms with the default normaliser, memory versions,
    facts at a location from a dominating block). A load whose location holds a fact is
    forwarded: its result is renamed to the value of `f` that holds the fact (the stored value,
    or the earlier load's result). `fwdPre f` is `f` without the forwarded loads, those values
    renamed, and each pure statement whose term is an integer constant replaced by an `iconst`.
    `fwdOk f` is the checker's verdict on that copy, `checkCert f (fwdPre f) cert` with the
    certificate `emit` gives (untrusted). `checkCertC` (and `symsCopy`, the hoisting mode) tries,
    after `foldPre f bs` and `foldPreK f bs`, the same two on `fwdPre f` when `fwdOk f`;
    `checkC`/`emitC` try them only after the existing copies fail, so nothing accepted before
    takes another path. Family 7 gains `selfCmp`: `icmp cc ty x x` with `x` of static type `ty`
    is the constant (`eq`, `uge`, `ule`, `sge`, `sle`: 1, the others 0; Cranelift 0.135.0's
    `opts/icmp.isle`). It takes the load-against-load conditions once both loads have one term.
  - Proof: no new memory invariant. The checker's is used: the certificate's facts hold at
    each block, and a removed load reads the fact's value or is `stuck` (`evalInst_load_of_holds`).
    So `check_sound` gives `fwdOk_simMU : fwdOk f = true → FunSimMU f (fwdPre f)`
    (`FV/Opt/Proof/MidValFwd.lean`), composed with the unchanged `foldPre_simU`/`foldPreK_simU`
    into `fwdFoldPre_simMU`/`fwdFoldPreK_simMU`. `check_soundC_norm`, `check_soundC_normT`,
    `check_soundC_normD` and `symsCopy_soundD` keep their statements; their proofs take the two new
    cases. `ruleSoundD_selfCmp` (`intcc_self`; the operand has a value, of type `ty` by `tyAt_val`)
    extends `ruleSoundD_dropStep`; `normSoundD_stdD` keeps its statement. No theorem statement
    changes.
  - Witnesses (`FVTest/Opt/MidValFwdWitness.lean`): a branch on a byte loaded right after storing
    1 to the same address against a `jump` to the `then` block, and `icmp eq x, x` against a
    `jump` to the `then` block, each accepted, rejected by main's `checkC` (`checkCPrev`, main's
    family 7); negative: the `jump` to the `else` block, `icmp ult x, x` against the `then` block,
    each rejected; three real pairs of the corpus (crypto-bigint ×2: a stored constant; a
    constant stored, reloaded, stored to a second slot and reloaded; serde_json: two loads of one
    field compared), each rejected by main's `checkC`, `checkCertC` decided, the simulation, and
    `fwdOk` decided with the forwarding simulations. Audit: `scripts/audit/midval.lean`
    (1,395 theorems, standard axioms, `native_decide` only in the marked witnesses).
  - Measured (2026-11-27, the shared corpus, main ccd4c6847's `midval-check --cert --cond --hoist`
    against this one's): 119,833 → 120,258 (+425, 98.3 % → 98.7 %), 0 lost, every accepted pair
    re-checks `ok`. The forwarding alone gives +412; `selfCmp` adds 13. Of the 452 fold pairs,
    388 are accepted. The other 37 gained pairs stopped later in the prep before (26 on a stored
    block parameter, `rewrite:operand store param→res … [prep]`).
    `cargo fv test --release` on the 9 crates (2026-11-27, clifv-remote, main ccd4c6847's code
    (MidendNext7's runs on a161e8d9f, whose tree differs only in docs) against this one's ab6769f70), in plain
    mode and with `--lean-link --verified`: binary check 48/48 → 48/48 both ways, verified 121,767 →
    121,767, left out of the region 0 → 0 (plain) and 1 → 1 (`--lean-link --verified`), tests the
    same as stock's on all 9 both ways, validated 117,866 → 118,236 (96.8 → 97.1 %; per function
    116,737 → 117,095, at link level 1,129 → 1,141; up on 8 crates, sha3 unchanged), byte-identical
    to stock 96,120 → 96,402 (78.9 → 79.2 %, the same in both modes); `cargo fv test` wall summed
    4,109 → 3,921 s (plain; both runs overlapped a full gate) and 4,419 → 4,252 s
    (`--lean-link --verified`).
* **Family 8: comparisons with an offset, saturating differences, products of constants,
  differences of sums** (agent MidendNext8; recount and choice #1119 issuecomment-7214657352). On
  main f2635bda8, 1,621 pairs were rejected. By first blocking reason, after the branch-condition
  mode (an explain build of main's checker with MidendNext3's `§D`/`§T` divergence terms, the
  same verdicts on every pair; `fam8.py`): `icmp eq/ne (x + k1), k2` 176, constant against
  value 152 (80 of them a `return 1` against a kept load), saturating differences `(x - y) >u x`
  151, the operand tail with no shape above 10 pairs 143, masks and bit tricks 137, narrowing of
  extended operations 119, overflow tests `(x + k) >u x` 113, products of constants 95,
  `(x + z) - (y + z)` 74, multiply-high 72, folds left after `fwdPre` 58, `symbol_value + 0` 58,
  and smaller ones. This family takes the five one-node shapes, after Cranelift 0.136's
  `opts/cprop.isle`, `opts/icmp.isle` and `opts/arithmetic.isle`:
  - Compiler side (`FV/Opt/MidVal.lean`): `fam8Step`, the first step of `Norm.stdD f =
    Norm.orElse (Norm.guard fam8Step) (Norm.orElse (Norm.stdT f) (Norm.guard (dropStep (atomTy
    f))))`. First, because a node is normalised once: `icmpUnit` would leave `icmp ne (x + k), 0`
    for `icmp ugt (x + k), 0`, and `mulPow2` a shift for `imul (imul x c1) 2^s`. `cmpOff`:
    `icmp cc ty (iadd ty x k) c` with constants `k`, `c` is `icmp cc' ty x (c' - k)` for
    `offCmp cc c = (cc', c')` (`eq`/`ne` with `c`; `ugt 0`, `ule 0`, `ult 1`, `uge 1` as `ne`/`eq`
    with `0`), and `icmp ugt/ule ty (iadd ty x k) x` with `k ≠ 0` is `icmp ult/uge ty x (-k)`
    (`icmp eq/ne ty x 0` when `-k = 1`; `selfOff`). `cmpSub`: `icmp ugt/ule ty (isub ty x y) x` is
    `icmp ugt/ule ty y x` (`icmp ult/uge ty x y` when `y` is a constant and `x` is not), and `icmp
    uge/ult ty x (isub ty x y)` is `icmp uge/ult ty x y`. `mulMul`: `imul ty (imul ty x c1) c2` is
    `imul ty x (c1 * c2)` unless `c1 * c2` is a power of two. `subAdds`: `isub ty (iadd ty p q)
    (iadd ty r s)` with a term common to both sums is the difference of the other two. The
    constants are interned first (`fam8Aux` in `internD`). `condChain` (family 3) takes `f`'s
    condition `icmp ne ty x c` against `g`'s branch on `iadd ty x k` with `c = -k` as the wrapper
    `icmp ne _, 0`, which `cmpOff` normalises to `f`'s condition in `condPrep`'s copy (without it,
    5 pairs main accepts were lost).
  - Proof (`FV/Opt/Proof/MidValNormFam8.lean`): one `RuleSoundD` lemma per rule, from the
    operands' values (`tmVal_bin_ops`) and `BitVec` identities: `add_beq_sub` (`x + k == c` iff
    `x == c - k`), `ugt_zero`/`ule_zero`/`ult_one`/`uge_one` for `offCmp_spec`, `ult_add_self`
    (`x <u x + k` iff `x <u -k` for `k ≠ 0`, through `toNat` and one case split) for
    `selfOff_spec`, `ult_sub_self` (`x <u x - y` iff `x <u y`), `BitVec.mul_assoc`, and
    `sub_add_add_*` (`subAdds` drops the common term, so it needs the operands' values: a
    `NormSoundD` rule like family 7's). `ruleSoundD_fam8Step`; `normSoundD_stdD` moved here from
    `MidValNormDrop.lean` with its statement unchanged and the new composition as its proof.
    No theorem statement changes.
  - Witnesses (`FVTest/Opt/MidValFam8Witness.lean`): `(x + 1) == 5` against `x == 4`, `(x - 3) >u
    x` against `x <u 3`, `(x - y) >u x` against `y >u x`, `(x * 7) * 8` against `x * 56`,
    `(x + 1) - (y + 1)` against `x - y`, each accepted and rejected with main's normaliser
    (`*_prev_rejects`), and a branch on `(x - 1) != 0` against a branch on `x - 1` (accepted
    before and after); negative: `x == 5`, `x <u 2`, `x >u y`, `x * 48`, `y - x`, the swapped
    branch, each rejected; four real pairs of the corpus (crypto-bigint's test build: core's
    range `Step::backward_overflowing`, itertools, proptest, criterion), each rejected by main's
    `checkC` with main's normaliser (`checkCPrev`), `checkCertC` decided, and the simulation.
    Audit: `scripts/audit/midval.lean` (1,450 theorems, standard axioms, `native_decide` only in
    the marked witnesses).
  - Measured (2026-11-27, the shared corpus, main f2635bda8's `midval-check --cert --cond --hoist`
    against this one's): 120,258 → 120,867 (+609, 98.7 % → 99.2 %), 0 lost, every accepted pair
    re-checks `ok`; by main's first blocking family: `icmp eq/ne (x + k1), k2` 152, saturating
    differences 144, overflow tests 109, products of constants 95, `(x + z) - (y + z)` 74, and 35
    whose first blocker was another shape (16 folds, 10 constant or value against value, 9
    others).
    `cargo fv test --release` on the 9 crates (2026-11-27, clifv-remote, main f2635bda8's code
    against this one's 96c4ea485), in plain mode and with `--lean-link --verified`: binary check
    48/48 → 48/48 both ways, verified 121,767 → 121,767, left out of the region 0 → 0 (plain) and
    1 → 1 (`--lean-link --verified`), tests the same as stock's on all 9 both ways, validated
    118,236 → 118,826 (97.1 → 97.6 %; per function 117,095 → 117,673, at link level 1,141 →
    1,153; up on 8 crates, blake2 unchanged), byte-identical to stock 96,432 → 96,742 (79.2 →
    79.4 %, the same in both modes); `cargo fv test` wall summed 2,201 → 2,187 s (plain) and
    2,531 → 2,563 s (`--lean-link --verified`).
* **Family 9: masks, narrowed shifts, complements, extensions, comparisons of extensions and of
  `<=>`, `select` as min/max, multiply-high** (agents MidendNext10, MidendNext11). On main
  26c49c216, 1,012 pairs were rejected. By first blocking reason (MidendNext8's explain build,
  the same verdicts as main's checker on all 121,879 pairs; `fam8.py`): constant against value
  154, the operand tail with no shape above 10 pairs 151, masks and bit tricks 137 (`(x & y) |
  ~y` 80, `~(x - 1)` 16), narrowing of extended operations 119 (all `ireduce (ishl (uextend x)
  k)`), `x + 0` 73, multiply-high 71, extensions 55, folds left after `fwdPre` 42, `select` as
  min/max 42, `<=>` 31, and smaller ones. This family takes the one-node shapes among them,
  after Cranelift 0.136's `opts/bitops.isle`, `arithmetic.isle`, `extends.isle`,
  `spaceship.isle` and `selects.isle`:
  - Compiler side (`FV/Opt/MidVal.lean`): `fam9Step (atomTy f)`, the second step of `Norm.stdD f
    = Norm.orElse (Norm.guard fam8Step) (Norm.orElse (Norm.guard (fam9Step (atomTy f)))
    (Norm.orElse (Norm.stdT f) (Norm.guard (dropStep (atomTy f)))))`. `borMask`: `bor ty (band ty
    x y) z` with constants `y`, `z = ~y` is `bor ty x z` (also on the node `narrowStep` builds for
    a narrowed `bor`); `borMaskRe`: `bor ty (bor ty (band ty x y) k1) k2` with `k1 | k2 = ~y` is
    `bor ty x (k1 | k2)`. `notDec`: `bnot (iadd x -1)` and `bnot (isub x 1)` are `ineg x`,
    `bnot (iadd (bnot x) y)` (either order) is `isub x y`. `redShl` (typed): `ireduce ty (ishl
    wty (extend wty x) k)` with `x` of static type `ty` and `s = k mod width(wty)` below `ty`'s
    width is `ishl ty x s`. `redUn` (typed): `ireduce ty (ineg/bnot wty (extend wty x))` is
    `ineg/bnot ty x`. `extExt`: `uextend (uextend x)` and `sextend (uextend x)` are `uextend x`,
    `sextend (sextend x)` is `sextend x`. `extCmp` (typed): `icmp slt/sge i64 (uextend i64 x) 0`
    with `x` of static type `i32` is the constant `0`/`1`; `icmp cc wty (sextend wty x) 0` with
    `cc` `eq`, `ne` or signed is `icmp cc xt x 0`. `shipCmp`: `icmp cc i8 ((x >u y) - (x <u y))
    k` (or signed) for `k` in `0`, `-1`, `1` and the codes `spaceship.isle` names is the
    comparison of `x` and `y` it stands for. `selMinMax`: `select (icmp cc x y) x y` and `select
    (icmp cc x y) y x` with an ordering `cc` are `umin`/`umax`/`smin`/`smax x y`. `mulHi` (typed):
    `ushr/sshr ty (imul ty (ext ty x) (ext ty y)) k` with `x`, `y` of static type `half`, `ty`
    twice as wide and `k = width(half)` is `ext ty (umulhi/smulhi half x y)` (the `ireduce`
    above it then cancels, `redExt`). The constants and the high product are
    interned first (`fam9Aux` in `internD`).
  - Dropped, measured on the corpus: `-(y - x) = x - y` with `x * -1 = -x` (lost 665 pairs main
    accepts, in `isub`/`iadd` forms); `icmp ne (uextend x) 0 = icmp ne x 0` (lost 52, branch
    conditions through `condChain`); comparisons with an extreme constant (`x <=u UMAX`, `x <s SMIN`, …;
    lost 3).
  - Proof (`FV/Opt/Proof/MidValNormFam9.lean`): one `RuleSoundD` lemma per rule, from the
    operands' values (`tmVal_un_ops`, `tmVal_ext_ops`, `tyAt_val`) and `BitVec` identities:
    `or_and_not` (`(x & y) | ~y = x | ~y`; `borMask_val` in `MidValNormFam4.lean`, where the
    proof of `narrowStep` uses it, statement unchanged), `not_add_neg_one`, `not_sub_one`,
    `not_not_add`, `setWidth_ishl_ext` (the low `m` bits of `(ext x) << s` are `x << s` for `s <
    m`), `setWidth_unary_ext`, `uext_uext`/`sext_sext`/`sext_uext`, `toInt_uext`,
    `sext_cmp_zero`, `ship_spec` (`(x > y) - (x < y)` is `1`, `0` or `-1`), `sel_mm`,
    `ushr_uext_mul`/`sshr_sext_mul` (the high half of the double-width product).
    `ruleSoundD_fam9Step`; `normSoundD_stdD` moved here from `MidValNormFam8.lean` with its
    statement unchanged (byte-identical) and the new composition as its proof. No theorem
    statement changes.
  - Witnesses (`FVTest/Opt/MidValFam9Witness.lean`): `(x & 63) | -64` against `x | -64`, `((x &
    -16) | 3) | 12` against `x | 15`, `~(x + -1)` against `-x`, `~(~x + y)` against `x - y`,
    `ireduce.i32 ((uextend.i64 x) << 7)` against `x << 7`, `ireduce.i32 (-(sextend.i64 x))`
    against `-x`, `uextend.i64 (uextend.i32 x)` against `uextend.i64 x`, `(uextend.i64 x) <s 0`
    against `0`, `(sextend.i64 x) >s 0` against `x >s 0`, `((x >u y) - (x <u y)) == -1` against
    `x <u y`, `select (x >u y) x y` against `umax x y`, and the `i128` product's high half against
    `umulhi x y`, each accepted and rejected with main's normaliser (`*_prev_rejects`);
    look-alikes rejected: the mask `62`, `k1 | k2 ≠ ~y`, `~(x + 1)`, `y - x`, the amount `33`,
    `~x`, `uextend` of `sextend`, a sign extension `<s 0`, `x <s 0`, `x >u y`, `umin`, `smulhi`;
    five real pairs of the corpus (crypto-bigint's test build: num-bigint twice, fastrand,
    num-integer, clap_builder), each rejected by main's `checkC` with main's normaliser
    (`checkCPrev`), `checkCertC` decided, and the simulation. Audit: `scripts/audit/midval.lean`
    (1,553 theorems, standard axioms, `native_decide` only in the marked witnesses).
  - Measured (2026-11-27, the shared corpus, main 26c49c216's checker against this one's,
    `midval-check --cert --cond --hoist`): 120,867 → 121,229 (+362, 99.2 % → 99.5 %), 0 lost,
    every accepted pair re-checks `ok`; by main's first blocking family: narrowing 119, masks and
    bit tricks 112, multiply-high 41, extensions 32, `<=>` 29, `select` as min/max 18, 11 whose
    first blocker was another shape (7 operand tail, 4 folds).
    `cargo fv test --release` on the 9 crates (2026-11-27, clifv-remote, main 26c49c216's code
    (MidendNext8's runs of 96c4ea485, the same code) against this one's aaa093ca5), in plain mode
    and with `--lean-link --verified`: binary check 48/48 → 48/48 both ways, verified 121,767 →
    121,767, left out of the region 0 → 0 (plain) and 1 → 1 (`--lean-link --verified`), tests the
    same as stock's on all 9 both ways, validated 118,826 → 119,140 (97.6 → 97.8 %; per function
    117,673 → 117,868, at link level 1,153 → 1,272; up on 8 crates, blake2 unchanged),
    byte-identical to stock 96,742 → 96,882 (79.4 → 79.6 %, the same in both modes); `cargo fv
    test` wall summed 2,187 → 2,196 s (plain) and 2,563 → 2,549 s (`--lean-link --verified`; most
    of this branch's runs beside a full gate or another agent's crate build).
* **Family 10: pairs of constants, doubled sums, zero offsets** (agent MidendNext12). On main
  bdf5e92b3, 650 pairs were rejected. By first blocking reason (an explain build of main's
  checker, the same verdicts on all 121,879 pairs; `fam8.py`, whole divergence terms grouped by
  `eshape.py`): constant against value 162 (80 of them chains `(a & 1) & (b & 1)` against `((a &
  b) & …) & 1`, 40 sums `(x + k1) + (y + k2)` against `(x + y) + (k1 + k2)`, 24 of those `(x + k) *
  2`), the operand tail with no shape above 10 pairs 159, `x + 0` 73 (52 the `y + 0` that
  `affStep` leaves for `(y + k) - k`, 21 `symbol_value + 0`), folds left after `fwdPre` 38, alias
  ordering 29, shifts 27, skeleton changes 25, extensions 23, and smaller ones. This family takes
  the sums and the zero offsets, after Cranelift 0.136's `opts/cprop.isle` (`((a op B) op (c op
  D)) ==> ((a op c) op (B op D))`) and `arithmetic.isle` (`x + 0`):
  - Compiler side (`FV/Opt/MidVal.lean`): `fam10Step (atomTy f)`, the third step of `Norm.stdD f
    = Norm.orElse (Norm.guard fam8Step) (Norm.orElse (Norm.guard (fam9Step (atomTy f)))
    (Norm.orElse (Norm.guard (fam10Step (atomTy f))) (Norm.orElse (Norm.stdT f) (Norm.guard
    (dropStep (atomTy f))))))`. `pairRe`: `op ty (op ty x k1) (op ty y k2)` with `op` one of
    `iadd`, `imul`, `band`, `bor`, `bxor` and constants `k1`, `k2` of type `ty` is `op ty m (k1 op
    k2)` for the term `m` of `op ty x y`, and `m` itself when `k1 op k2` is neutral; not for an
    `imul` by a power of two. `dblRe`: `imul ty a 2`, `imul ty 2 a` and `ishl ty a 1` are `iadd ty
    a a`, then `pairRe` (`(x + k) + (x + k)` is `(x + x) + 2k`). `idNode`: `op ty a k` with `k`
    neutral and `a` a node whose result type is `ty` (a `symbol_value`, which has no static type
    for `idStep`) is `a`. `affZero` (typed): a node whose affine form is `y + 0` with `y` of static
    type `ty` is `y`. The term `op ty x y` and the constant are interned first (`fam10Aux` in
    `internD`).
  - Proof (`FV/Opt/Proof/MidValNormFam10.lean`): one `RuleSoundD` lemma per rule. `pairRe_val`
    from `pairOp_spec` (`(x op k1) op (y op k2) = (x op y) op (k1 op k2)`, `swap_mid` with
    `BitVec`'s associativity and commutativity) and `rNeutral_spec`; `dblOf_spec` (`a * 2 = a + a`,
    `a << 1 = a + a`: `add_self_eq_mul_two`, `shl_one`); `idNode_val` (the node's value has its
    result type: `Opt.evalInst_types`); `ruleSoundD_affZero` (`affPlan_spec`, and `tyAt_val` for
    `y`, which `affPlan_reach` reaches from the node). `ruleSoundD_fam10Step`; `normSoundD_stdD`
    moved here from `MidValNormFam9.lean` with its statement unchanged (byte-identical) and the
    new composition as its proof. No theorem statement changes.
  - Witnesses (`FVTest/Opt/MidValFam10Witness.lean`): `(x & 1) & (y & 1)` against `(x & y) & 1`,
    `(x + 16) + (y + 16)` against `(x + y) + 32`, `(x + 5) + (y + -5)` against `x + y`, `2 * (x +
    16)` against `(x + x) + 32`, `(x + 8) - 8` against `x`, each accepted and rejected with main's
    normaliser (`*_prev_rejects`); look-alikes rejected: the mask `3`, the sum `31`, `(x + x) + 16`,
    `(x + 8) - 7`; four real pairs of the corpus (crypto-bigint's test build: clap_builder,
    regex_syntax, proptest, crypto_bigint), each rejected by main's `checkC` with main's
    normaliser (`checkCPrev`), `checkCertC` decided, and the simulation. Audit:
    `scripts/audit/midval.lean` (1,589 theorems, standard axioms, `native_decide` only in the
    marked witnesses).
  - Measured (2026-11-27, the shared corpus, main bdf5e92b3's checker against this one's,
    `midval-check --cert --cond --hoist`): 121,229 → 121,441 (+212, 99.5 % → 99.6 %), 0 lost,
    every accepted pair re-checks `ok`; by main's first blocking family: constant against value
    117, `x + 0` 69, `select` as min/max 16 (sums under a `umax`), operand tail 10.
    `cargo fv test --release` on the 9 crates (2026-11-27/28, clifv-remote, main bdf5e92b3's code
    (MidendNext11's runs of aaa093ca5, the same code) against this one's 9c9c8666d), in plain mode
    and with `--lean-link --verified`: binary check 48/48 → 48/48 both ways, verified 121,767 →
    121,767, left out of the region 0 → 0 (plain) and 1 → 1 (`--lean-link --verified`), tests the
    same as stock's on all 9 both ways, validated 119,140 → 119,339 (97.8 → 98.0 %; up on 7
    crates, num-traits and sha3 unchanged), byte-identical to stock 96,882 → 97,008 (79.6 →
    79.7 %, the same in both modes); `cargo fv test` wall summed 2,196 → 3,488 s (plain) and
    2,549 → 4,128 s (`--lean-link --verified`; this branch's runs beside two full gates and
    another agent's crate runs).
