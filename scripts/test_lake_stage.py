import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("lake-stage.py")
HEADER = '"2026-03-17"'


def stage(d, entries, files=None):
    """A staging directory `d`: outputs.jsonl of `entries` [(hash, output)] and the files."""
    d.mkdir(parents=True, exist_ok=True)
    (d / "outputs.jsonl").write_text("\n".join([HEADER, *(json.dumps(e) for e in entries)]) + "\n")
    for f in files if files is not None else [o for _, o in entries if isinstance(o, str)]:
        (d / f).write_text(f"bytes of {f}")


class LakeStageTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.t = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def mappings(self, *lines):
        m = self.t / "outputs.jsonl"
        m.write_text("\n".join([HEADER, *lines]) + "\n")
        return m

    def run_stage(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *map(str, args)], capture_output=True, text=True)

    def test_takes_artifacts_from_any_staging_directory(self):
        # the baseline holds an unchanged module, a wave stage the rebuilt one; the build's
        # mappings name both, and a module the build no longer uses stays out
        stage(self.t / "in/base", [("a1", "aaaaaaaaaaaaaaaa.ltar"), ("old", "0000000000000000.ltar")])
        stage(self.t / "in/stage-w4-0", [("b1", "bbbbbbbbbbbbbbbb.ltar")])
        m = self.mappings('["b1","bbbbbbbbbbbbbbbb.ltar"]', '["a1","aaaaaaaaaaaaaaaa.ltar"]',
                          '["e1","aaaaaaaaaaaaaaaa.ltar"]')
        r = self.run_stage(m, self.t / "out", "--from", self.t / "in")
        self.assertEqual(r.returncode, 0, r.stderr)
        out = self.t / "out"
        self.assertEqual(sorted(p.name for p in out.iterdir()),
                         ["aaaaaaaaaaaaaaaa.ltar", "bbbbbbbbbbbbbbbb.ltar", "outputs.jsonl"])
        # outputs.jsonl is the mappings file, as `lake cache stage` copies it
        self.assertEqual((out / "outputs.jsonl").read_text(), m.read_text())
        self.assertEqual((out / "bbbbbbbbbbbbbbbb.ltar").read_text(), "bytes of bbbbbbbbbbbbbbbb.ltar")

    def test_nested_outputs_and_numbers(self):
        # Lake's collectOutputDescrs: arrays and objects are searched, a number is a content
        # hash without extension, null and booleans name nothing; a later line for an input
        # hash replaces an earlier one
        stage(self.t / "in/s", [], files=["00000000000000ff", "cccccccccccccccc.o", "dddddddddddddddd.c"])
        m = self.mappings(json.dumps(["x", "ffffffffffffffff.ltar"]),
                          json.dumps(["x", [255, {"o": "cccccccccccccccc.o", "f": True}]]),
                          json.dumps(["y", {"c": "dddddddddddddddd.c", "n": None}]))
        r = self.run_stage(m, self.t / "out", "--from", self.t / "in")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(sorted(p.name for p in (self.t / "out").iterdir()),
                         ["00000000000000ff", "cccccccccccccccc.o", "dddddddddddddddd.c", "outputs.jsonl"])

    def test_missing_artifact_fails_unless_skipped(self):
        # an artifact made in job assemble itself is in no downloaded staging directory: assemble
        # stages exactly those (--skip: what the downloads hold), and publish then finds them all
        stage(self.t / "in/base", [("a1", "aaaaaaaaaaaaaaaa.ltar")])
        m = self.mappings('["a1","aaaaaaaaaaaaaaaa.ltar"]', '["n1","eeeeeeeeeeeeeeee.ltar"]')
        r = self.run_stage(m, self.t / "out", "--from", self.t / "in")
        self.assertEqual(r.returncode, 1)
        self.assertIn("eeeeeeeeeeeeeeee.ltar", r.stderr)
        cache = self.t / "cache"
        cache.mkdir()
        (cache / "eeeeeeeeeeeeeeee.ltar").write_text("new")
        (cache / "aaaaaaaaaaaaaaaa.ltar").write_text("bytes of aaaaaaaaaaaaaaaa.ltar")
        # what assemble unstaged (scripts/lake-unstage.py --list, appended per batch)
        skip = self.t / "unstaged.jsonl"
        skip.write_text(HEADER + '\n["a1","aaaaaaaaaaaaaaaa.ltar"]\n' + HEADER + "\n")
        r = self.run_stage(m, self.t / "extra", "--from", cache, "--skip", skip)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(sorted(p.name for p in (self.t / "extra").iterdir()),
                         ["eeeeeeeeeeeeeeee.ltar", "outputs.jsonl"])
        r = self.run_stage(m, self.t / "out2", "--from", self.t / "in", "--from", self.t / "extra")
        self.assertEqual(r.returncode, 0, r.stderr)


if __name__ == "__main__":
    unittest.main()
