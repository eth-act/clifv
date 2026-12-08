import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parent.parent / ".github/scripts/wait-wave.sh"

# a fake `gh api ... --jq FILTER`: prints the next listing of tests' jobs, through jq
FAKE_GH = """#!/usr/bin/env bash
n=$(cat "$STATE/n" 2>/dev/null || echo 0)
echo $(( n + 1 )) > "$STATE/n"
f="$STATE/listing.$n"
[[ -f $f ]] || f=$(ls "$STATE"/listing.* | sort -t. -k2 -n | tail -n 1)
[[ $(cat "$f") == FAIL ]] && exit 1
while [[ $# -gt 0 && $1 != --jq ]]; do shift; done
jq -r "$2" "$f"
"""


def job(name, status, conclusion=None):
    return json.dumps({"name": name, "status": status, "conclusion": conclusion})


class WaitWaveTest(unittest.TestCase):
    def run_wait(self, listings, count, wave=4):
        with tempfile.TemporaryDirectory() as t:
            t = Path(t)
            (t / "bin").mkdir()
            gh = t / "bin/gh"
            gh.write_text(FAKE_GH)
            gh.chmod(0o755)
            for i, jobs in enumerate(listings):
                (t / f"listing.{i}").write_text(jobs if jobs == "FAIL" else '{"jobs": [' + ", ".join(jobs) + "]}")
            env = {**os.environ, "PATH": f"{t / 'bin'}:{os.environ['PATH']}", "STATE": str(t),
                   "GITHUB_REPOSITORY": "o/r", "GITHUB_RUN_ID": "1", "WAIT_POLL_S": "0"}
            r = subprocess.run(["bash", str(SCRIPT), str(wave), str(count)], capture_output=True, text=True,
                               env=env, timeout=60)
            self.assertEqual(r.returncode, 0, r.stderr)
            return r.stdout.strip(), int((t / "n").read_text()) if (t / "n").exists() else 0

    def test_waits_for_every_shard(self):
        # the second shard job is not listed yet, then running; other waves' jobs do not count
        listings = [
            [job("Build wave 4 (0) / shard 0", "in_progress"), job("Build wave 3 (0) / shard 0", "completed", "failure")],
            [job("Build wave 4 (0) / shard 0", "completed", "success"), job("Build wave 4 (1) / shard 1", "in_progress")],
            "FAIL",
            [job("Build wave 4 (0) / shard 0", "completed", "success"), job("Build wave 4 (1) / shard 1", "completed", "success"),
             job("Build wave 40", "in_progress")],
        ]
        self.assertEqual(self.run_wait(listings, 2), ("success", 4))

    def test_a_failed_or_cancelled_shard_fails_the_wave(self):
        for conclusion in ("failure", "cancelled"):
            listings = [[job("Build wave 4 (0) / shard 0", "completed", "success"),
                         job("Build wave 4 (1) / shard 1", "completed", conclusion)]]
            self.assertEqual(self.run_wait(listings, 2)[0], "failure")

    def test_no_shard_planned(self):
        self.assertEqual(self.run_wait([], 0), ("skipped", 0))


if __name__ == "__main__":
    unittest.main()
