import importlib.util, pathlib, tempfile, unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("exe_closure", HERE / "exe-closure.py")
ec = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ec)

# Main's code needs Defs; Defs's module Big also holds proofs and imports the heavy Proof.
# Lemma (non-code) imports Proof as well, so cutting Main -> Big alone leaves Proof reachable.
IMPORTS = {
    "Main": ["Big", "Lemma", "Util"],
    "Big": ["Proof", "Util"],
    "Lemma": ["Proof"],
    "Proof": ["Util"],
    "Util": [],
}
SECS = {"Main": 1, "Big": 10, "Lemma": 5, "Proof": 100, "Util": 1}.__getitem__
CODE = {"Main", "Util"}


class Gains(unittest.TestCase):
    def test_edge_gain_counts_only_work_no_other_path_keeps(self):
        rows = ec.edge_gains(IMPORTS, ["Main"], CODE, SECS)
        self.assertEqual(rows, [(10, "Main", "Big"), (5, "Main", "Lemma")])

    def test_cuts_compose(self):
        rows = ec.edge_gains(IMPORTS, ["Main"], CODE, SECS, frozenset({("Main", "Lemma")}))
        self.assertEqual(rows, [(110, "Main", "Big")])

    def test_floor_and_greedy(self):
        self.assertEqual(ec.floor(IMPORTS, ["Main"], CODE), {"Main", "Util"})
        seq = ec.greedy(IMPORTS, ["Main"], CODE, SECS, 5)
        self.assertEqual(seq, [(10, "Main", "Big", 107), (105, "Main", "Lemma", 2)])

    def test_critical_path_takes_the_heaviest_chain(self):
        # Main > Big > Proof > Util (1 + 10 + 100 + 1) beats Main > Lemma > Proof > Util (107)
        mods = ec.closure(IMPORTS, ["Main"])
        self.assertEqual(ec.critical_path(IMPORTS, mods, SECS), (112, ["Main", "Big", "Proof", "Util"]))
        cut = ec.closure(IMPORTS, ["Main"], frozenset({("Main", "Big")}))
        self.assertEqual(ec.critical_path(IMPORTS, cut, SECS), (107, ["Main", "Lemma", "Proof", "Util"]))

    def test_header_imports_ignore_generated_source(self):
        src = ('/- c -/\nimport A\n-- note\nimport B\n\n/-! doc -/\ndef f : String := "\nimport C\n"\n')
        with tempfile.TemporaryDirectory() as d:
            p = pathlib.Path(d) / "M.lean"
            p.write_text(src)
            self.assertEqual(ec.header_imports(p, {"A", "B", "C"}), ["A", "B"])


if __name__ == "__main__":
    unittest.main()
