import FV.Link.MidSourceRoutesSyms
import FV.Link.MidSourceTBSyms
import FV.Link.TypedCompileSourceCp
import FV.E2E.MidValExecProvenRI
import FV.E2E.StaticShareRI
import FV.E2E.TypedProductionChecksRI
import FVTest.Link.OutFitsR1RealWitness

-- #1086: the typed checks over the externs a function invokes. The link contract `LinkSys.OkTRI`
-- (`outFits` for the externs a function calls directly, or all when it has an indirect call;
-- `indSig` with stack-passed parameters at the call sites' locations; `indOutFits`), the world
-- theorems applied at the restricted environment `env.only (InvokedA g)`, the checks
-- `okRWithTSRI`, the RI chain up to the binary theorems, the compilers switched to `okRWithTSRI`
-- (the `…_correct*` theorems with their texts, re-proved), the three changed texts and the
-- witnesses.

-- The contracts at the restricted environment.
#print axioms E2E.LinkSys.invokedA_of_frame
#print axioms E2E.LinkSys.onlyFn_returned
#print axioms E2E.LinkSys.xCallsOk_only
#print axioms E2E.LinkSys.xCallsIndOk_only
#print axioms E2E.LinkSys.regCompatInd_only
#print axioms E2E.LinkSys.callLg_only
#print axioms E2E.LinkSys.xni_mono
#print axioms E2E.LinkSys.locsOf_of_abiMatch
#print axioms E2E.LinkSys.argsAt_of_locs

-- `OkTRI`: the call contracts per invoked extern, the run at `env.only`, the program theorems.
#print axioms E2E.LinkSys.xCallsOkTRI
#print axioms E2E.LinkSys.xCallsIndOkTRI
#print axioms E2E.LinkSys.xniTRI
#print axioms E2E.LinkSys.runLoop_onlyTRI
#print axioms E2E.LinkSys.reach_onlyTRI
#print axioms E2E.LinkSys.trapsExplicit_onlyTRI
#print axioms E2E.LinkSys.thm_ofTRI
#print axioms E2E.LinkSys.thmTRI
#print axioms E2E.LinkSys.budget_KTRI
#print axioms E2E.backend_correct_program_coreTRI
#print axioms E2E.backend_correct_program_budgetTRI
#print axioms E2E.LinkSys.thmG_ofTRI
#print axioms E2E.LinkSys.thmGTRI
#print axioms E2E.backend_correct_program_coreXTRI
#print axioms E2E.backend_correct_program_peakXTRI

-- The checks `okRWithTSRI`.
#print axioms E2E.LinkCheck.mem_calledNames
#print axioms E2E.LinkCheck.outFitsIWithB_sound
#print axioms E2E.LinkCheck.locsOf_of_tys_purposes
#print axioms E2E.LinkCheck.indSigBI_sound
#print axioms E2E.LinkCheck.indBCI_sound
#print axioms E2E.LinkCheck.indOutFitsB_sound
#print axioms E2E.LinkCheck.indFastCI_eq
#print axioms E2E.LinkCheck.linkChksWithTSXRI_of
#print axioms E2E.LinkCheck.okRWithTSRI_eq_fast
#print axioms E2E.LinkCheck.okRWithTSRI_soundTRI
#print axioms E2E.LinkCheck.staticChksWithTSRI_eq_set

-- The RI chain up to the binary theorems.
#print axioms E2E.SemanticStackBound.okBTS_soundRI
#print axioms E2E.SemanticStackBound.crate_correct_stackNTSRI
#print axioms E2E.SemanticBinary.binary_correctTSRI
#print axioms E2E.SemanticExecBytes.binary_correct_exec_provenTSRI
#print axioms E2E.SemanticExecBytes.binary_correct_exec_depth_provenTSRI
#print axioms E2E.SemanticExecBytes.binary_correct_exec_peak_provenTSRI
#print axioms E2E.SemanticExecBytes.binary_correct_exec_provenTSRI_mid
#print axioms E2E.SemanticExecBytes.binary_correct_exec_peak_provenTSRI_mid
#print axioms E2E.SemanticExecBytes.binary_correct_exec_provenTSRI_midS
#print axioms E2E.SemanticExecBytes.binary_correct_exec_peak_provenTSRI_midS
#print axioms E2E.SemanticBinary.trapsExplicit_of_runTSRI
#print axioms E2E.SemanticBinary.trapsExplicit_of_runDTSRI

-- The typed Stock checker's crate proofs (`link-check --lean`) under `okRWithTSRI`.
#print axioms E2E.TypedProductionChecks.fnsBProductionRI_append
#print axioms E2E.TypedProductionChecks.okRProductionRI_of_checks
#print axioms E2E.TypedProductionChecks.crate_correct_productionRI
#print axioms E2E.TypedProductionChecks.crate_correct_stackRI

-- The compilers on `okRWithTSRI`: the theorems with their texts, re-proved.
#print axioms Link.SemanticCompilerWith.attemptT_eq_fast
#print axioms Link.SemanticCompilerWith.attemptT_correct
#print axioms Link.SemanticCompilerWith.attemptT_correct_depth
#print axioms Link.SemanticCompilerWith.attemptT_correct_peak
#print axioms Link.SemanticCompilerWith.attemptT_correct_source
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peak
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceTB
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakTB
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceCp
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakCp
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceMid
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakMid
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceMidS
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakMidS
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceTBMid
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakTBMid
#print axioms Link.SemanticCompilerWith.attemptT_correct_sourceTBMidS
#print axioms Link.SemanticCompilerWith.attemptT_correct_source_peakTBMidS
#print axioms Link.TypedCompilerWith.attempt_eq_fast
#print axioms Link.TypedCompilerWith.attempt_correct
#print axioms Link.TypedCompilerWith.attempt_correct_depth
#print axioms Link.TypedCompilerWith.attempt_correct_peak
#print axioms Link.TypedCompilerWith.attempt_correct_source
#print axioms Link.TypedCompilerWith.attempt_correct_source_peak
#print axioms Link.TypedCompilerWith.attempt_correct_sourceCp
#print axioms Link.TypedCompilerWith.attempt_correct_source_peakCp
#print axioms Link.TypedCompilerWith.attempt_cleanup_eq
#print axioms Link.TypedStockShared.attemptTFrom_eq
#print axioms Link.TypedStockShared.stockFailsRI_isEmpty

-- The three changed texts (rule (a)).
#print axioms Link.SemanticCompilerWith.attemptT_spec
#print axioms Link.TypedCompilerWith.attempt_spec
#print axioms Link.TypedStockShared.attemptTFrom_stockFails

-- Witnesses: the old texts are false; `attemptT_correct` applies to the blake3-shaped functions;
-- the `outFits` and `indSig` negatives.
#print axioms E2E.OutFitsR1Witness.checks_true -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.parts -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.attemptT_spec_old_false -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.attempt_spec_old_false -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.attemptTFrom_stockFails_old_false -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.applies_at
#print axioms E2E.OutFitsR1Witness.correct_applies_g -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.correct_applies_f -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.crate_correctRI_applies -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.checksOF_true -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.outFits_negative -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.outFits_direct_false -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.checksIS_true -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.locs_differ -- witness: native_decide
#print axioms E2E.OutFitsR1Witness.indSig_negative -- witness: native_decide

-- blake3's real `test_hash_many_fn` and `test_hash_many#1` (debug dumps): left out before #1086,
-- `attemptT_correct` applies to them since.
#print axioms E2E.OutFitsR1RealWitness.checks_true -- witness: native_decide
#print axioms E2E.OutFitsR1RealWitness.parts -- witness: native_decide
#print axioms E2E.OutFitsR1RealWitness.correct_applies_fn -- witness: native_decide
#print axioms E2E.OutFitsR1RealWitness.correct_applies_t1 -- witness: native_decide
