import importlib.util, json, os, pathlib, re, shutil, subprocess, sys, tempfile, unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("ci_build_plan", HERE / "ci-build-plan.py")
cbp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(cbp)

LAKEFILE = 'name = "t"\n[[lean_lib]]\nname = "FV"\n[[lean_lib]]\nname = "FVTest"\n'
# the shape of FVTest/Isle/Interp.lean: a check that reads a file while the module elaborates
INTERP = 'import FV.A\n#eval show IO Unit from do\n  let _ ← IO.FS.readFile "FVTest/Isle/oracle/cases.trace"\n'
TREE = {
    "lakefile.toml": LAKEFILE,
    "lean-toolchain": "leanprover/lean4:v4.34.1\n",
    "FV/A.lean": "def a := 1\n",
    "FV/B.lean": "import FV.A\ndef b := a\n",
    "FVTest/Isle/Interp.lean": INTERP,
    "FVTest/Isle/oracle/cases.trace": "case 1 -> 2\n",
    "corpus/clif/x.clif": "function %x() {}\n",
    "scripts/fetch-third-party.sh": "WASMTIME_COMMIT=aaaa\n",
    "scripts/gate-expected-counts.txt": "fv-demo 2 1372 1372\n",
    "docs/TO-PROVE.md": "x\n",
    "LEARNINGS.md": "x\n",
}


class UntracedInputs(unittest.TestCase):
    def test_directories_no_module_build_reads(self):
        ok = [".github/workflows/full-gate.yml", "docs/a/b.md", "crate-proofs/Crates/AArith.lean",
              "rust/crates/cargo-fv/src/bincheck.rs", "examples/survey/Cargo.lock",
              "scripts/gate-line-check.py", "scripts/audit/e2e.lean", "LEARNINGS.md", "AGENTS.md",
              "docs/with space.md"]
        self.assertEqual(cbp.untraced_inputs(ok), [])

    def test_possible_inputs(self):
        bad = ["FVTest/Isle/oracle/cases.trace", "corpus/clif/x.clif", "scripts/fetch-third-party.sh",
               "third_party/NOTICE-lnsym.md", "FV/README.md", "rust-toolchain.toml", ".gitattributes",
               "FV/Removed.lean", "docsx/a.md", "tools/x.py"]
        self.assertEqual(cbp.untraced_inputs(bad), sorted(bad))


class PlanRepo:
    """A small repository with a base commit, and the planner run on it."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        self.write(TREE)
        self.git("init", "-q")
        self.base = self.commit()

    def tearDown(self):
        self.tmp.cleanup()

    def git(self, *a):
        r = subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", "-c", "commit.gpgsign=false", *a],
                           cwd=self.root, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return r.stdout.strip()

    def write(self, files):
        for f, text in files.items():
            p = self.root / f
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", "c")
        return self.git("rev-parse", "HEAD")

    def plan(self, *extra):
        out = self.root / "plan.json"
        out.unlink(missing_ok=True)
        r = subprocess.run([sys.executable, str(HERE / "ci-build-plan.py"), "--root", str(self.root), "--base", self.base,
                            "--out", str(out), *extra, "FV", "FVTest"], capture_output=True, text=True)
        planned = None
        if out.exists():
            planned = sorted(m for w in json.loads(out.read_text())["waves"] for s in w for m in s["modules"])
        return r, planned


class Plan(PlanRepo, unittest.TestCase):
    def test_fixture_alone_differs_from_a_named_baseline(self):
        # review finding (CiGate3Review 1): a branch stacked on a PR's head changes only the file
        # FVTest.Isle.Interp reads while it elaborates; with that PR's run as `base-run` the plan
        # held no module, and the cached result of the old fixture stood for the new one
        self.write({"FVTest/Isle/oracle/cases.trace": "case 1 -> 3\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("FVTest/Isle/oracle/cases.trace", r.stderr)
        self.assertIn("run without base-run", r.stderr)
        self.assertIsNone(planned)

    def test_every_untraced_input_is_refused(self):
        for f, text in (("corpus/clif/x.clif", "function %y() {}\n"), ("scripts/fetch-third-party.sh", "WASMTIME_COMMIT=bbbb\n"),
                        ("FVTest/Isle/oracle/new file.trace", "x\n"), ("FVTest/Isle/oracle/caf\u00e9.trace", "x\n")):
            self.write({f: text})
            self.commit()
            r, planned = self.plan("--explicit-base")
            self.assertNotEqual(r.returncode, 0, f)
            self.assertIn(f, r.stderr)
            self.assertIsNone(planned, f)
            self.base = self.git("rev-parse", "HEAD")

    def test_deleted_fixture_is_refused(self):
        (self.root / "FVTest/Isle/oracle/cases.trace").unlink()
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIsNone(planned)

    def test_fixture_moved_into_an_allowed_directory(self):
        # review finding (CiGate3Review 2): git reported an exact rename by its new name only, so
        # the fixture moved to scripts/ looked like a new script; Interp still reads the old path
        (self.root / "FVTest/Isle/oracle/cases.trace").rename(self.root / "scripts/cases.trace")
        self.commit()
        self.assertEqual(self.git("diff", "--name-only", self.base, "HEAD"), "scripts/cases.trace")
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("FVTest/Isle/oracle/cases.trace", r.stderr)
        self.assertIsNone(planned)

    def test_fixture_replaced_by_a_link_to_a_module(self):
        # review finding (CiGate3Review 3): the changed path was followed before it was classified,
        # so a fixture that became a symbolic link to a module source counted as that module
        self.write({"FVTest/Unrelated.lean": "def u := 1\n"})
        (self.root / "FVTest/Isle/oracle/cases.trace").unlink()
        (self.root / "FVTest/Isle/oracle/cases.trace").symlink_to("../../Unrelated.lean")
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("FVTest/Isle/oracle/cases.trace", r.stderr)
        self.assertIsNone(planned)
        r, planned = self.plan()   # the automatic baseline: the module the link leads to, and the
        self.assertEqual(r.returncode, 0, r.stderr)   # fixture's reader (#1012)
        self.assertEqual(planned, ["FVTest.Isle.Interp", "FVTest.Unrelated"])

    def test_allowed_file_read_through_a_link(self):
        # the baseline already holds a link from a fixture's place into docs/ (file or directory):
        # a change behind it is a change of what the module reads
        (self.root / "FVTest/Isle/oracle/cases.trace").unlink()
        (self.root / "FVTest/Isle/oracle/cases.trace").symlink_to("../../../docs/cases.trace")
        (self.root / "FVTest/Isle/more").symlink_to("../../docs/more")
        self.write({"docs/cases.trace": "case 1 -> 2\n", "docs/more/a/b.trace": "x\n", "docs/other.md": "x\n"})
        self.base = self.commit()
        for f in ("docs/cases.trace", "docs/more/a/b.trace"):
            self.write({f: "changed\n", "docs/other.md": f})
            self.commit()
            r, planned = self.plan("--explicit-base")
            self.assertNotEqual(r.returncode, 0, f)
            self.assertIn(f + " (through FVTest/Isle/", r.stderr)
            self.assertNotIn("docs/other.md", r.stderr)
            self.assertIsNone(planned, f)
            self.base = self.git("rev-parse", "HEAD")
        self.write({"docs/other.md": "y\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, [])

    def test_removed_or_renamed_module_is_refused(self):
        # its old path is no module source any more: a named baseline does not guess what read it
        (self.root / "FV/B.lean").rename(self.root / "FV/C.lean")
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("FV/B.lean", r.stderr)
        r, planned = self.plan()
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, ["FV.C"])

    def test_tooling_and_documents_plan_nothing(self):
        # the stacked gate-tooling branch: workflow, scripts, Rust tool, documents, crate proofs
        self.write({".github/workflows/full-gate.yml": "on: push\n", "scripts/gate-expected-counts.txt": "fv-demo 2 1400 1400\n",
                    "rust/crates/cargo-fv/src/bincheck.rs": "fn f() {}\n", "docs/TO-PROVE.md": "y\n", "LEARNINGS.md": "y\n",
                    "crate-proofs/Crates/AArith.lean": "theorem t : True := trivial\n", "docs/caf\u00e9 notes.md": "x\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, [])

    def test_module_sources_are_planned_with_their_importers(self):
        self.write({"FV/A.lean": "def a := 2\n", "docs/TO-PROVE.md": "y\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, ["FV.A", "FV.B", "FVTest.Isle.Interp"])

    def test_global_input_plans_everything(self):
        self.write({"lean-toolchain": "leanprover/lean4:v4.35.0\n", "FVTest/Isle/oracle/cases.trace": "case 1 -> 3\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, ["FV.A", "FV.B", "FVTest.Isle.Interp"])

    def test_unknown_commit_is_no_plan_on_a_named_baseline(self):
        self.base = "0" * 40
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIsNone(planned)
        r, planned = self.plan()   # the automatic baseline: everything, as before
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, ["FV.A", "FV.B", "FVTest.Isle.Interp"])

    def test_explicit_needs_a_base(self):
        r = subprocess.run([sys.executable, str(HERE / "ci-build-plan.py"), "--root", str(self.root), "--explicit-base",
                            "--out", str(self.root / "plan.json"), "FV", "FVTest"], capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertFalse((self.root / "plan.json").exists())

    def test_automatic_baseline_is_unchanged(self):
        # without --explicit-base the planner does what it did: module sources only
        self.write({"FV/B.lean": "import FV.A\ndef b := a + 1\n", "docs/with space.md": "x\n"})
        self.commit()
        r, planned = self.plan()
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(planned, ["FV.B"])


class ElaborationInputs(PlanRepo, unittest.TestCase):
    """#1012: with the automatic baseline, a change to a file that modules read while they
    elaborate planned no module."""

    READERS = {
        "FVTest/Isle/Opt.lean": 'import FV.A\n#eval show IO Unit from do\n  let _ ← IO.FS.readFile "FVTest/Isle/oracle/opt.trace"\n',
        "FVTest/Isle/OptCorpus.lean": 'import FVTest.Isle.Opt\n#eval show IO Unit from do\n  let _ ← IO.FS.readFile "FVTest/Isle/oracle/opt_corpus.trace"\n',
        "FVTest/Isle/Pretty.lean": 'import FV.A\n#eval show IO Unit from do\n  let _ ← IO.FS.readFile "third_party/wasmtime/cranelift/codegen/x.isle"\n',
        "FVTest/Isle.lean": "import FVTest.Isle.Interp\nimport FVTest.Isle.Pretty\n",
        "FVTest/Top.lean": "import FVTest.Isle\n",
        "FVTest/Isle/oracle/opt.trace": "x\n", "FVTest/Isle/oracle/opt_corpus.trace": "file corpus/clif/x.clif\n",
        "FVTest/Isle/oracle/cases.clif": "function %c() {}\n",
    }

    def setUp(self):
        super().setUp()
        self.write(self.READERS)
        self.base = self.commit()

    def planned_after(self, files=None, delete=()):
        self.write(files or {})
        for f in delete:
            (self.root / f).unlink()
        self.commit()
        r, planned = self.plan()
        self.assertEqual(r.returncode, 0, r.stderr)
        self.base = self.git("rev-parse", "HEAD")
        return r, planned

    def test_the_issues_repro(self):
        # only fixtures change: `0 of N modules planned` before
        r, planned = self.planned_after({"FVTest/Isle/oracle/cases.trace": "case 1 -> 3\n\n",
                                         "FVTest/Isle/oracle/opt.trace": "broken\n"})
        self.assertEqual(planned, ["FVTest.Isle", "FVTest.Isle.Interp", "FVTest.Isle.Opt", "FVTest.Isle.OptCorpus",
                                   "FVTest.Top"])
        self.assertIn("2 module(s) read a file while they elaborate", r.stderr)
        self.assertIn("FVTest.Isle.Interp FVTest.Isle.Opt", r.stderr)

    def test_each_input_plans_its_reader_and_the_importers(self):
        isle = ["FVTest.Isle", "FVTest.Top"]
        for files, expected in (
                ({"FVTest/Isle/oracle/cases.trace": "case 1 -> 4\n"}, ["FVTest.Isle.Interp"] + isle),
                ({"FVTest/Isle/oracle/opt_corpus.trace": "file corpus/clif/y.clif\n"}, ["FVTest.Isle.OptCorpus"]),
                ({"corpus/clif/x.clif": "function %y() {}\n"}, ["FVTest.Isle.OptCorpus"]),
                ({"corpus/clif/new one.clif": "function %z() {}\n"}, ["FVTest.Isle.OptCorpus"]),
                ({"scripts/fetch-third-party.sh": "WASMTIME_COMMIT=bbbb\n"}, isle + ["FVTest.Isle.Pretty"])):
            _, planned = self.planned_after(files)
            self.assertEqual(planned, sorted(expected), list(files))

    def test_deleted_and_moved_inputs(self):
        _, planned = self.planned_after(delete=["corpus/clif/x.clif"])
        self.assertEqual(planned, ["FVTest.Isle.OptCorpus"])
        # git reports an exact rename by its new name only; the old name is the reader's input
        (self.root / "FVTest/Isle/oracle/cases.trace").rename(self.root / "docs/cases.trace")
        _, planned = self.planned_after()
        self.assertEqual(planned, ["FVTest.Isle", "FVTest.Isle.Interp", "FVTest.Top"])

    def test_a_source_change_and_an_input_change_together(self):
        _, planned = self.planned_after({"FV/B.lean": "import FV.A\ndef b := a + 1\n",
                                         "corpus/clif/x.clif": "function %y() {}\n"})
        self.assertEqual(planned, ["FV.B", "FVTest.Isle.OptCorpus"])

    def test_other_files_plan_nothing(self):
        # the oracle's own input (no module reads it), documents, other scripts
        r, planned = self.planned_after({"FVTest/Isle/oracle/cases.clif": "function %d() {}\n", "docs/TO-PROVE.md": "y\n",
                                         "scripts/gate-expected-counts.txt": "fv-demo 2 1400 1400\n", "corpus/README.md": "x\n"})
        self.assertEqual(planned, [])
        self.assertNotIn("read a file while they elaborate", r.stderr)

    def test_a_reader_outside_the_targets_is_not_planned(self):
        self.write({"FVTest/Isle/oracle/cases.trace": "case 1 -> 5\n"})
        self.commit()
        out = self.root / "plan.json"
        r = subprocess.run([sys.executable, str(HERE / "ci-build-plan.py"), "--root", str(self.root), "--base", self.base,
                            "--out", str(out), "FV"], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(out.read_text())["planned"], 0)

    def test_a_named_baseline_still_refuses_them(self):
        self.write({"FVTest/Isle/oracle/cases.trace": "case 1 -> 6\n"})
        self.commit()
        r, planned = self.plan("--explicit-base")
        self.assertNotEqual(r.returncode, 0)
        self.assertIsNone(planned)


class Estimates(unittest.TestCase):
    """The planner's cost model on small module graphs (no baseline: everything is planned)."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def tree(self, modules, table):
        """`modules`: {name: [imports]}; `table`: scripts/lake-module-peaks.tsv rows {name: secs}."""
        (self.root / "lakefile.toml").write_text('name = "t"\n[[lean_lib]]\nname = "FV"\n')
        for m, imps in modules.items():
            p = self.root / (m.replace(".", "/") + ".lean")
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text("".join(f"import {i}\n" for i in imps) + "def x := 1\n")
        (self.root / "scripts").mkdir(exist_ok=True)
        (self.root / "scripts/lake-module-peaks.tsv").write_text(
            "# h\n" + "".join(f"{m}\t1000\t{s}\n" for m, s in table.items()))

    def plan(self, *a, targets=("FV",)):
        out = self.root / "plan.json"
        r = subprocess.run([sys.executable, str(HERE / "ci-build-plan.py"), "--root", str(self.root), "--out", str(out),
                            *map(str, a), *targets], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr)
        return json.loads(out.read_text())

    def test_unrecorded_chain_takes_the_library_median(self):
        # 30 trivial modules without a record in a chain: at a flat 60 s each they made a fake
        # 30-minute critical path; at their library's median (2 s) the recorded 10-minute module
        # sets it
        chain = {f"FV.C{i}": ([f"FV.C{i - 1}"] if i else []) for i in range(30)}
        small = {f"FV.S{i}": [] for i in range(4)}
        self.tree({**chain, **small, "FV.Big": []}, {"FV.Big": 600, **{m: 2 for m in small}})
        self.assertEqual(self.plan("--single-shard-max", 0)["critical_path_s"], 600)

    def test_later_profile_overrides(self):
        # the newest CI timings (a second --profile) replace the committed table's stale record
        self.tree({"FV.Opt.Proof.RuleShifts1": [], "FV.A": []}, {"FV.Opt.Proof.RuleShifts1": 945, "FV.A": 10})
        fresh = self.root / "fresh.tsv"
        fresh.write_text("FV.Opt.Proof.RuleShifts1\t4000\t3251\n")
        plan = self.plan("--profile", self.root / "scripts/lake-module-peaks.tsv", "--profile", fresh,
                         "--time-scale", 2.0, "--prefix-scale", "FV.Opt.Proof.=1.5")
        shard = [s for w in plan["waves"] for s in w if "FV.Opt.Proof.RuleShifts1" in s["modules"]]
        self.assertEqual([s["estimate_s"] for s in shard], [round(3251 * 2.0 * 1.5)])

    def test_small_plan_is_one_shard(self):
        # at most --single-shard-max serial seconds: one shard in the first wave
        self.tree({f"FV.M{i}": [] for i in range(12)}, {f"FV.M{i}": 200 for i in range(12)})
        plan = self.plan("--waves", 4)
        self.assertEqual([len(w) for w in plan["waves"]], [1, 0, 0, 0])
        self.assertEqual(len(plan["waves"][0][0]["modules"]), 12)
        self.assertGreater(len(self.plan("--waves", 4, "--single-shard-max", 2000)["waves"][0]), 1)

    def test_align_last(self):
        # the full gate's assemble job needs waves 1-3 and waits for wave 4 itself: with
        # --align-last the planned waves are the last ones, in the same order
        self.tree({f"FV.M{i}": [] for i in range(12)}, {f"FV.M{i}": 200 for i in range(12)})
        plan = self.plan("--waves", 4, "--align-last")
        self.assertEqual([len(w) for w in plan["waves"]], [0, 0, 0, 1])

    def test_align_last_keeps_wave_order(self):
        self.tree({"FV.H": [], **{f"FV.I{i}": ["FV.H"] for i in range(6)}},
                  {"FV.H": 900, **{f"FV.I{i}": 600 for i in range(6)}})
        first = self.plan("--waves", 4, "--single-shard-max", 0, "--shards", 3)["waves"]
        last = self.plan("--waves", 4, "--single-shard-max", 0, "--shards", 3, "--align-last")["waves"]
        self.assertGreater(sum(map(bool, first)), 1)
        self.assertEqual([w for w in last if w], [w for w in first if w])
        self.assertTrue(last[-1])

    def test_targets_file(self):
        self.tree({"FV.A": [], "FV.B": ["FV.A"], "FV.C": []}, {})
        tf = self.root / "targets.txt"
        tf.write_text("FV.B\n\n")
        plan = self.plan("--targets-file", tf, targets=())
        self.assertEqual(sorted(m for w in plan["waves"] for s in w for m in s["modules"]), ["FV.A", "FV.B"])
        r = subprocess.run([sys.executable, str(HERE / "ci-build-plan.py"), "--root", str(self.root)],
                           capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("no targets", r.stderr)

    def test_shared_imports_built_in_fewer_shards(self):
        # two diamonds, each a 600 s import under four 300 s sinks, in one wave of two shards:
        # the balanced packing mixed a sink of the second into the first shard, so both shards
        # built FV.H2; packing by closure overlap builds each import once, the wave as long
        self.tree({"FV.H1": [], "FV.H2": [], **{f"FV.A{i}": ["FV.H1"] for i in range(4)},
                   **{f"FV.B{i}": ["FV.H2"] for i in range(4)}},
                  {"FV.H1": 600, "FV.H2": 600, **{f"FV.{g}{i}": 300 for g in "AB" for i in range(4)}})
        plan = self.plan("--waves", 1, "--shards", 2, "--single-shard-max", 0)
        self.assertEqual(sorted(sorted(s["modules"]) for s in plan["waves"][0]),
                         [["FV.A0", "FV.A1", "FV.A2", "FV.A3", "FV.H1"],
                          ["FV.B0", "FV.B1", "FV.B2", "FV.B3", "FV.H2"]])
        self.assertEqual(max(s["estimate_s"] for s in plan["waves"][0]), 1200)

    def test_packing_keeps_the_limits(self):
        # one 600 s import under twelve 600 s sinks: the balanced packing used three shards
        # (the import built three times); two shards are as fast, one would take 3000 s
        self.tree({"FV.H": [], **{f"FV.S{i:02}": ["FV.H"] for i in range(12)}},
                  {"FV.H": 600, **{f"FV.S{i:02}": 600 for i in range(12)}})
        for shards, want in (4, 2), (1, 1):
            plan = self.plan("--waves", 1, "--shards", shards, "--single-shard-max", 0)
            wave = plan["waves"][0]
            self.assertEqual(len(wave), want)
            self.assertEqual({m for s in wave for m in s["modules"]},
                             {"FV.H", *(f"FV.S{i:02}" for i in range(12))})
            self.assertEqual(max(s["estimate_s"] for s in wave), 1800 if shards > 1 else 3000)

    def test_estimate_slack(self):
        # one shard builds both imports once but takes 2400 s (plan 2550 s); two shards take
        # 2100 s (plan 2250 s) and build FV.H1 twice: the leaner plan only within the slack
        both = ["FV.H0", "FV.H1"]
        imps = [both, both, ["FV.H1"], ["FV.H1"], ["FV.H1"], ["FV.H1"], both, both]
        secs = [600, 900, 900, 600, 100, 600, 100, 300]
        self.tree({"FV.H0": [], "FV.H1": [], **{f"FV.S{i}": m for i, m in enumerate(imps)}},
                  {"FV.H0": 900, "FV.H1": 900, **{f"FV.S{i}": s for i, s in enumerate(secs)}})
        for slack, est, shards in (0.1, 2250, 2), (0.15, 2550, 1):
            plan = self.plan("--waves", 1, "--shards", 4, "--single-shard-max", 0, "--estimate-slack", slack)
            self.assertEqual((plan["estimate_s"], len(plan["waves"][0])), (est, shards))


class Profiles(unittest.TestCase):
    def test_three_and_four_columns(self):
        with tempfile.TemporaryDirectory() as t:
            p = pathlib.Path(t) / "p.tsv"
            p.write_text("# h\nA\t4096\t10\nB\t4096\t20\t1024\n")
            prof = cbp.lsb.load_profile([p])
        G = cbp.GiB
        self.assertEqual(prof, {"A": (4 * G, 10.0, None), "B": (4 * G, 20.0, G)})
        cap = lambda r, model: cbp.lsb.est_cap(r, 1.2, 3 * G, 6 * G, 22 * G, model)
        # rss: 4G x 1.2 + 0.5G -> 6G; anon (where recorded): 1G x 1.2 + 1G -> 3G
        self.assertEqual(cap(prof["B"], "rss"), 6 * G)
        self.assertEqual(cap(prof["B"], "anon"), 3 * G)
        self.assertEqual(cap(prof["A"], "anon"), 6 * G)
        self.assertEqual(cap(None, "anon"), 6 * G)

    def test_imports_come_from_the_header_only(self):
        # a proof emitter holds generated Lean source with `import` lines in a string literal
        with tempfile.TemporaryDirectory() as t:
            p = pathlib.Path(t) / "M.lean"
            p.write_text('/- doc\nimport FV.X -/\n-- c\nmodule\npublic import FV.A\nimport FV.B\n'
                         'def src := "\nimport FV.C\n"\n')
            mods = {"FV.A": 0, "FV.B": 0, "FV.C": 0, "FV.X": 0}
            self.assertEqual(cbp.lsb.header_imports(p, mods), ["FV.A", "FV.B"])


class Workflow(unittest.TestCase):
    def test_plan_step_fails_with_the_planner(self):
        # the step pipes the planner into tee: without pipefail its refusal left the step green
        text = (HERE.parent / ".github/workflows/full-gate.yml").read_text()
        step = text[text.index("      - name: Plan\n"):]
        step = step[:step.index("      - uses:")]
        run = step[step.index("        run: |\n"):]
        self.assertLess(run.index("set -o pipefail"), run.index("scripts/ci-build-plan.py"))
        self.assertIn("${EXPLICIT:+--explicit-base}", run)
        self.assertIn("EXPLICIT: ${{ steps.base.outputs.run && inputs.base-run }}", step)

    @unittest.skipUnless(shutil.which("jq"), "needs jq (present on the CI runners)")
    def test_baseline_only_from_runs_of_this_repository(self):
        # #1021: an artifact named lake-full of a pull request run from a fork (its head branch
        # may be called main) was taken as the baseline
        text = (HERE.parent / ".github/workflows/full-gate.yml").read_text()
        step = text[text.index("      - name: Find baseline build\n"):text.index("      - name: Plan\n")]
        named, automatic = re.findall(r"--jq '(.*?)'\)", step, re.S)

        def artifact(run, branch, created, head_repo=1, repo=1, expired=False):
            return {"expired": expired, "created_at": created,
                    "workflow_run": {"id": run, "head_sha": f"{run:040x}", "head_branch": branch,
                                     "repository_id": repo, "head_repository_id": head_repo}}

        def pick(program, artifacts):
            r = subprocess.run(["jq", "-r", program], input=json.dumps({"artifacts": artifacts}), text=True,
                               capture_output=True, env={"OWN_BRANCH": "agent/x", "PATH": os.environ["PATH"]})
            self.assertEqual(r.returncode, 0, r.stderr)
            return r.stdout.split()

        ours = [artifact(1, "main", "2026-11-01"), artifact(2, "agent/x", "2026-11-02"), artifact(3, "agent/y", "2026-11-09")]
        fork = [artifact(7, "main", "2026-11-10", head_repo=2), artifact(8, "agent/x", "2026-11-11", head_repo=2),
                artifact(9, "main", "2026-11-12", head_repo=None, repo=None)]
        self.assertEqual(pick(automatic, ours), ["2", f"{2:040x}"])
        self.assertEqual(pick(automatic, ours + fork), ["2", f"{2:040x}"])        # newer, but not ours
        self.assertEqual(pick(automatic, fork), [])
        self.assertEqual(pick(automatic, ours[:1] + [artifact(4, "main", "2026-11-05", expired=True)]), ["1", f"{1:040x}"])
        self.assertEqual(pick(named, ours[2:]), ["3", f"{3:040x}"])               # any branch of ours, by hand
        self.assertEqual(pick(named, fork[:1]), [])
        self.assertEqual(pick(named, fork[2:]), [])

    @unittest.skipUnless(shutil.which("jq"), "needs jq (present on the CI runners)")
    def test_executables_baseline_only_from_runs_of_this_repository(self):
        # job exes's lake-exes: the same filter (#1021); any branch of ours only by hand (base-run)
        text = (HERE.parent / ".github/workflows/full-gate.yml").read_text()
        step = text[text.index("      - name: Find executables baseline\n"):text.index("      - name: Plan executables\n")]
        (program,) = re.findall(r"--jq '(.*?)'\)", step, re.S)

        def artifact(run, branch, created, head_repo=1, repo=1, expired=False):
            return {"expired": expired, "created_at": created,
                    "workflow_run": {"id": run, "head_sha": f"{run:040x}", "head_branch": branch,
                                     "repository_id": repo, "head_repository_id": head_repo}}

        def pick(artifacts, base_run=""):
            r = subprocess.run(["jq", "-r", program], input=json.dumps({"artifacts": artifacts}), text=True,
                               capture_output=True,
                               env={"OWN_BRANCH": "agent/x", "BASE_RUN": base_run, "PATH": os.environ["PATH"]})
            self.assertEqual(r.returncode, 0, r.stderr)
            return r.stdout.split()

        ours = [artifact(1, "main", "2026-11-01"), artifact(2, "agent/x", "2026-11-02"), artifact(3, "agent/y", "2026-11-09")]
        fork = [artifact(7, "main", "2026-11-10", head_repo=2), artifact(9, "main", "2026-11-12", head_repo=None, repo=None)]
        self.assertEqual(pick(ours + fork), ["2", f"{2:040x}"])
        self.assertEqual(pick(ours[:1] + [artifact(4, "main", "2026-11-05", expired=True)]), ["1", f"{1:040x}"])
        self.assertEqual(pick(ours[2:], base_run="3"), ["3", f"{3:040x}"])
        self.assertEqual(pick(fork, base_run="7"), [])


if __name__ == "__main__":
    unittest.main()
