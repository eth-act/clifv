import FVTest.Link.DeadCleanupWitnessDefs
import FV.Link.DeadCleanupExe

/-! Closed executable witness: the baseline and cleanup pipelines both link the
same nonempty source. Only the pure unused producer is removed. -/
namespace E2E.DeadCleanupExecutableWitness
set_option autoImplicit false
open E2E E2E.LinkCheck Link Backend

def baselineSpec : LinkSpec :=
  { spec with sizes := [(getOk (pipeT fixture.func fixture.k 0 (raJ fixture.ra fixture.j))).fb.words.size] }

def baselineFile0 : ByteArray :=
  placeholder baselineSpec.R baselineSpec.size
    (baselineSpec.addrs.map fun p => (BinCheck.symName p.1, p.2))

def checks : Bool :=
  (Link.compileExe baselineSpec baselineFile0).toBool &&
  (Link.DeadCleanup.compileExe spec file0).toBool &&
  decide (spec.sizes.sum < baselineSpec.sizes.sum)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Both actual executable compilations succeed and cleanup removes machine words. -/
theorem checks_true : checks = true := by native_decide

def file : ByteArray := getOk (Link.DeadCleanup.compileExe spec file0)

theorem compile_eq : Link.DeadCleanup.compileExe spec file0 = .ok file :=
by
  have h := checks_true
  simp only [checks, Bool.and_eq_true] at h
  exact getOk_eq h.1.2

theorem binary_checked : E2E.DeadCleanupBinCheck.BinOk spec.inputCleanup spec.data file :=
  Link.DeadCleanup.binOk_leanLink (Link.DeadCleanup.compileExe_spec compile_eq).2

end E2E.DeadCleanupExecutableWitness
