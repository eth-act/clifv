import pathlib, subprocess, sys, tomllib, unittest

HERE = pathlib.Path(__file__).resolve().parent


def run(*a):
    r = subprocess.run([sys.executable, str(HERE / "gate-roots.py"), *a], capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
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


if __name__ == "__main__":
    unittest.main()
