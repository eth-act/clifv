import pathlib, subprocess, sys, tomllib, unittest

HERE = pathlib.Path(__file__).resolve().parent


def run(*a, ok=True):
    r = subprocess.run([sys.executable, str(HERE / "gate-roots.py"), *a], capture_output=True, text=True)
    assert (r.returncode == 0) == ok, r.stderr
    return r.stdout.splitlines()


class GateRoots(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.roots, cls.closure = run(), run("--closure")

    def test_sorted_unique(self):
        for out in (self.roots, self.closure):
            self.assertEqual(out, sorted(set(out)))
        self.assertTrue(set(self.roots) <= set(self.closure))

    def test_every_executable_root(self):
        exes = {e["root"] for e in tomllib.loads((HERE.parent / "lakefile.toml").read_text())["lean_exe"]}
        self.assertEqual(exes - set(self.roots), set())

    def test_audit_import_in_closure(self):
        # scripts/audit imports it (its native_decide witness)
        self.assertIn("FV.E2E.StockGeneralDivChecks", self.closure)

    def test_evidence_module_outside(self):
        # imported only by docs/research/*-axioms.lean
        self.assertNotIn("FV.Backend.Proof.StockCmpZero32EqAllValuesWitness", self.closure)


class ExeRoots(unittest.TestCase):
    def test_exe_root(self):
        self.assertEqual(run("--exes", "lean-backend", "lean-link"),
                         ["FVTest.Backend.Main", "FVTest.Link.LeanLinkMain"])

    def test_exe_closure_without_proof_tables(self):
        # the gate executables do not import the optimizer proofs or the isel certificates
        # (#1293): job `exes` builds this closure by itself
        out = set(run("--exes", "lean-backend", "lean-link", "--closure"))
        self.assertIn("FVTest.Backend.Main", out)
        self.assertTrue(out <= set(run("--closure")))
        for m in ("FV.Opt.Proof.RuleShifts1", "FV.Backend.Proof.DefGenTab", "FV.Backend.Proof.IselPrgTab"):
            self.assertNotIn(m, out)

    def test_unknown_exe(self):
        run("--exes", "no-such-exe", ok=False)


if __name__ == "__main__":
    unittest.main()
