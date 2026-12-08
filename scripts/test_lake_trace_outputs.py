import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).with_name("lake-trace-outputs.py")
HEADER = '"2026-03-17"'


class LakeTraceOutputsTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.t = Path(self.tmp.name)
        self.build = self.t / "build"

    def tearDown(self):
        self.tmp.cleanup()

    def trace(self, rel, dep, outputs):
        p = self.build / rel
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps({"schemaVersion": "2025-09-10", "depHash": dep, "outputs": outputs}))

    def run_traces(self, staged_text, *flags):
        staged = self.t / "unstaged.jsonl"
        staged.write_text(staged_text)
        return subprocess.run([sys.executable, str(SCRIPT), *flags, str(self.build), str(staged)],
                              capture_output=True, text=True)

    def test_modules_take_their_staged_archive(self):
        # unpacked modules: the archive their input hash was staged with (the first staging
        # line wins, as in Lake's cache); an object file and an executable linked here: their
        # own artifact; a module that failed (`.nobuild` beside a trace) is not listed again
        module = {"m": False, "o": ["1111111111111111.olean"], "i": "2222222222222222.ilean", "c": "3333333333333333.c"}
        self.trace("lib/lean/FV/A.trace", "aaaa", module)
        self.trace("lib/lean/FV/B.trace", "bbbb", module)
        self.trace("lib/lean/FV/C.trace.nobuild", "cccc", None)
        self.trace("ir/FV/A.c.o.export.trace", "dddd", "4444444444444444.o")
        self.trace("bin/lean-backend.trace", "eeee", "5555555555555555")
        r = self.run_traces("\n".join([HEADER, '["aaaa","a000000000000000.ltar"]', '["bbbb","b000000000000000.ltar"]',
                                       HEADER, '["aaaa","a111111111111111.ltar"]', '["zzzz","z000000000000000.ltar"]']) + "\n")
        self.assertEqual(r.returncode, 0, r.stderr)
        lines = r.stdout.splitlines()
        self.assertEqual(lines[0], HEADER)
        self.assertEqual(sorted(lines[1:]), ['["aaaa","a000000000000000.ltar"]', '["bbbb","b000000000000000.ltar"]',
                                             '["dddd","4444444444444444.o"]', '["eeee","5555555555555555"]'])

    def test_a_module_built_here_needs_its_own_archive(self):
        # a shard: FV.X.New was built here, FV.Old restored. Without an archive Lake's -o would
        # pack it (the caller packs it alone with `FV.X.New:ltar`, or falls back to -o)
        module = {"o": ["1111111111111111.olean"]}
        self.trace("lib/lean/FV/X/New.trace", "ffff", module)
        self.trace("lib/lean/FV/Old.trace", "aaaa", module)
        staged = "\n".join([HEADER, '["aaaa","a000000000000000.ltar"]']) + "\n"
        r = self.run_traces(staged)
        self.assertEqual(r.returncode, 3)
        self.assertIn("FV.X.New", r.stderr)
        self.assertEqual(r.stdout, "")
        r = self.run_traces(staged, "--unpacked")
        self.assertEqual((r.returncode, r.stdout), (0, "FV.X.New\n"))
        # after `lake build FV.X.New:ltar`: Lake's .ltar.hash names the archive; --new lists
        # only what was made here
        (self.build / "ir/FV/X").mkdir(parents=True)
        (self.build / "ir/FV/X/New.ltar.hash").write_text("6666666666666666")
        r = self.run_traces(staged, "--new")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(r.stdout.splitlines(), [HEADER, '["ffff","6666666666666666.ltar"]'])
        r = self.run_traces(staged)
        self.assertEqual(sorted(r.stdout.splitlines()[1:]),
                         ['["aaaa","a000000000000000.ltar"]', '["ffff","6666666666666666.ltar"]'])

    def test_nothing_unstaged_has_no_schema_line(self):
        self.trace("lib/lean/FV/A.trace", "aaaa", {"o": []})
        self.assertEqual(self.run_traces("", "--new").returncode, 3)


if __name__ == "__main__":
    unittest.main()
