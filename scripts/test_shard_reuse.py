import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest

ROOT = Path(__file__).resolve().parent.parent
AGENT = ROOT / ".github/scripts/shard-reuse.py"
SCHED = ROOT / "scripts/lake-serial-build.py"

# a fake `lake` for a fake workspace (cwd): `build +M:ltar` packs, `cache stage/unstage` copy and
# log, `build [--no-build] M...` builds or restores (state/M) unless the cache holds M (cache/M)
FAKE_LAKE = r"""#!/usr/bin/env bash
if [[ $1 == build && $2 == +* ]]; then shift
  for f in "$@"; do m=${f#+}; m=${m%:ltar}; p=${m//.//}; h=$(echo -n "ltar$m" | md5sum | cut -c1-16)
    mkdir -p "$(dirname ".lake/build/ir/$p")"; echo "$h" > ".lake/build/ir/$p.ltar.hash"
    mkdir -p cache/artifacts; echo "archive of $m" > "cache/artifacts/$h.ltar"; done
elif [[ $1 == cache && $2 == stage ]]; then mkdir -p "$4"; cp "$3" "$4/outputs.jsonl"
  for a in $(tail -n +2 "$3" | python3 -c 'import sys, json; [print(json.loads(l)[1]) for l in sys.stdin if l.strip()]'); do
    cp "cache/artifacts/$a" "$4/"; done
elif [[ $1 == cache && $2 == unstage ]]; then tail -n +2 "$3/outputs.jsonl" >> unstaged.log
elif [[ $1 == build && $2 == --no-build ]]; then shift 2; rc=0
  for m in "$@"; do if [[ -e state/$m ]]; then :; elif [[ -e cache/$m ]]; then touch "state/$m"
    else echo "✖ [1/1] Building $m"; rc=1; fi; done; exit $rc
elif [[ $1 == build ]]; then shift
  for m in "$@"; do [[ -e cache/$m ]] || sleep 0.2; touch "state/$m"; echo "✔ Built $m"; done
else exit 9; fi
"""

# runs the agent of one shard with the artifact service replaced by a directory
DRIVER = textwrap.dedent("""
    import importlib.util, os, pathlib, shutil, sys
    spec = importlib.util.spec_from_file_location("sr", sys.argv[1])
    sr = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sr)
    arts = pathlib.Path(sys.argv[2])
    sys.argv[1:3] = []
    class Fake:
        def upload(self, name, path):
            shutil.copy(path, arts / (name + ".part"))
            os.rename(arts / (name + ".part"), arts / name)
        def listing(self):
            return {p.name: {} for p in arts.iterdir() if not p.name.endswith(".part")}
        def download(self, name, ids, path):
            shutil.copy(arts / name, path)
    sr.Artifacts, sr.POLL_S, sr.ROOT = Fake, 0, pathlib.Path.cwd()
    sr.schema_line = lambda: '"2026-03-17"'
    sys.exit(sr.main())
""")


def workspace(t, name):
    w = t / name
    for d in ("P", "scripts", "state", "cache", ".lake/build/lib/lean/P"):
        (w / d).mkdir(parents=True)
    (w / "lakefile.toml").write_text('[[lean_lib]]\nname = "P"\n')
    for m, imp in {"A": "", "B": "import P.A\n", "C": "import P.B\n", "D": "import P.A\n"}.items():
        (w / f"P/{m}.lean").write_text(imp)
    (w / "scripts/memcap.sh").write_text('#!/bin/bash\nexec "$@"\n')
    (w / "scripts/memcap.sh").chmod(0o755)
    (w / "scripts/lake-unstage.py").symlink_to(ROOT / "scripts/lake-unstage.py")
    return w


class ShardReuseTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.t = Path(self.tmp.name)
        (self.t / "bin").mkdir()
        (self.t / "bin/lake").write_text(FAKE_LAKE)
        (self.t / "bin/lake").chmod(0o755)
        self.env = {**os.environ, "PATH": f"{self.t / 'bin'}:{os.environ['PATH']}"}
        self.plan = self.t / "plan.json"
        self.plan.write_text(json.dumps({"waves": [[
            {"modules": ["P.A", "P.B", "P.C"]}, {"modules": ["P.A", "P.B", "P.D"]}, {"modules": ["P.X"]}]]}))

    def tearDown(self):
        self.tmp.cleanup()

    def agent(self, *args, cwd):
        return subprocess.Popen([sys.executable, "-c", DRIVER, str(AGENT), str(self.t / "arts"), *args],
                                cwd=cwd, env=self.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    def test_shared_modules_and_the_first_shard_that_needs_them(self):
        def plan(shard):
            peer = self.t / f"peer{shard}"
            r = subprocess.run([sys.executable, str(AGENT), "plan", str(self.plan), "1", str(shard), str(peer)],
                               capture_output=True, text=True)
            return r.returncode, peer
        rc, p0 = plan(0)
        self.assertEqual(rc, 0)
        self.assertEqual((p0 / "shared.tsv").read_text(), "P.A\t1\t1\nP.B\t1\t1\n")
        self.assertEqual((p0 / "wave.txt").read_text().split(), ["P.A", "P.B", "P.C", "P.D", "P.X"])
        rc, p1 = plan(1)
        self.assertEqual((rc, (p1 / "shared.tsv").read_text()), (0, "P.A\t0\t0\nP.B\t0\t0\n"))
        self.assertEqual(plan(2)[0], 1)

    def test_a_built_module_reaches_the_shard_that_waits_for_it(self):
        (self.t / "arts").mkdir()
        w0, w1 = workspace(self.t, "w0"), workspace(self.t, "w1")
        for m in ("A", "B"):
            (w0 / f".lake/build/lib/lean/P/{m}.trace").write_text(json.dumps({"depHash": f"dep{m}", "outputs": {}}))
        peers = []
        for k, w in ((0, w0), (1, w1)):
            peer = self.t / f"peer{k}"
            subprocess.run([sys.executable, str(AGENT), "plan", str(self.plan), "1", str(k), str(peer)],
                           check=True, capture_output=True)
            (peer / "start").mkdir()
            peers.append(peer)
        # shard 0 starts and builds both; shard 1 started P.B itself: only P.A is unstaged there
        (peers[1] / "claim").mkdir()
        (peers[1] / "claim/P.B").touch()
        procs = [self.agent("run", str(peers[k]), "--wave", "1", "--shard", str(k),
                            "--list", str(self.t / f"unstaged{k}.jsonl"), cwd=w) for k, w in ((0, w0), (1, w1))]
        time.sleep(0.5)
        (peers[0] / "start/P.A").touch()
        deadline = time.time() + 30
        while not (peers[1] / "started/P.A").exists() and time.time() < deadline:
            time.sleep(0.2)
        (peers[0] / "built/P.A").touch()
        (peers[0] / "built/P.B").touch()
        deadline = time.time() + 30
        while not (peers[1] / "ready/P.A").exists() and time.time() < deadline:
            time.sleep(0.2)
        for p in peers:
            (p / "stop").touch()
        logs = [p.communicate(timeout=30)[0] for p in procs]
        self.assertEqual([p.returncode for p in procs], [0, 0], logs)
        self.assertEqual((peers[1] / "started/P.A").read_text(), "0")
        self.assertFalse((peers[1] / "started/P.B").exists(), logs)
        self.assertTrue((peers[1] / "ready/P.A").exists(), logs)
        self.assertFalse((peers[1] / "ready/P.B").exists(), logs)
        unstaged = (w1 / "unstaged.log").read_text().split()
        self.assertEqual([json.loads(x)[0] for x in unstaged], ["depA"])
        self.assertEqual((self.t / "unstaged1.jsonl").read_text().splitlines()[1], unstaged[0])

    def test_scheduler_restores_what_arrives_and_builds_what_does_not(self):
        w = workspace(self.t, "w")
        peer = self.t / "peer"
        (peer / "started").mkdir(parents=True)
        (peer / "shared.tsv").write_text("P.A\t0\t3\nP.B\t0\t3\nP.D\t0\t3\n")
        # shard 3 has started P.A (it arrives below) and P.D (it never arrives); nobody P.B
        (peer / "started/P.A").write_text("3")
        (peer / "started/P.D").write_text("3")
        (w / "only.txt").write_text("P.A P.B P.C P.D")
        (w / "empty.tsv").write_text("")
        p = subprocess.Popen([sys.executable, str(SCHED), "--root", str(w), "--only", "only.txt",
                              "--out", str(self.t / "out"), "--record", str(self.t / "rec.tsv"),
                              "--profile", "empty.tsv", "--no-dedup", "--no-slice-gate", "--heavy-avail", "0",
                              "--pause-avail", "0", "--drift-time-scale", "0", "--peer-dir", str(peer),
                              "--peer-wait-base", "3", "--peer-wait-scale", "0", "--peer-grace", "1",
                              "P.C", "P.D"],
                             cwd=w, env=self.env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        time.sleep(1)
        (peer / "claim").mkdir(exist_ok=True)
        (peer / "claim/P.A").touch()
        (w / "cache/P.A").touch()
        (peer / "ready/P.A").touch()
        out = p.communicate(timeout=60)[0]
        self.assertEqual(p.returncode, 0, out)
        self.assertIn("reuse: restored P.A from another shard", out)
        self.assertIn("reuse: shard 3 has not sent P.D", out)
        self.assertEqual(sorted(x.name for x in (peer / "built").iterdir()), ["P.B", "P.C", "P.D"])
        self.assertEqual(sorted(x.name for x in (peer / "start").iterdir()), ["P.B", "P.D"])
        self.assertTrue((peer / "claim/P.B").exists())
        self.assertIn("1 modules restored from other shards, 1 built here", out)


if __name__ == "__main__":
    unittest.main()
