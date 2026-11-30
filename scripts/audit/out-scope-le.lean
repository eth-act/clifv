import FVTest.Backend.OutScopeLeWitness

-- #1152: `lean-backend --midval-opt`'s test that link-check's `outFits` check is no worse for the
-- optimised function, narrowed to the check over the invoked externs (`okRWithTSRI`, #1086). The
-- changed text (rule (a)) and the witnesses.
#print axioms outScopeB_of_le
#print axioms E2E.OutScopeLeWitness.checks_true -- witness: native_decide
#print axioms E2E.OutScopeLeWitness.parts -- witness: native_decide
#print axioms E2E.OutScopeLeWitness.outScopeLeB_fgi_false -- witness: native_decide
#print axioms E2E.OutScopeLeWitness.outFitsI_g -- witness: native_decide
#print axioms E2E.OutScopeLeWitness.outScopeB_of_le_old_false -- witness: native_decide
