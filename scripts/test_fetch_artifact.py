import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile

SCRIPT = Path(__file__).resolve().parent.parent / ".github/scripts/fetch-artifact.sh"

# the artifact listing; `gh run download` (the one-stream fallback) only leaves a marker
FAKE_GH = """#!/usr/bin/env bash
if [[ $1 == run ]]; then touch "$FALLBACK"; exit 0; fi
echo "7 $(stat -c %s "$ZIP") $DIGEST"
"""
# the redirect to the signed URL, then byte ranges of $ZIP (`-r S-E -o FILE URL`); FAIL_RANGES=1
# fails every range request
FAKE_CURL = """#!/usr/bin/env bash
range= out=
while [[ $# -gt 0 ]]; do
  case $1 in
    -w) echo "https://blob.example/zip"; exit 0 ;;
    -r) range=$2; shift ;;
    -o) out=$2; shift ;;
  esac
  shift
done
[[ -z ${FAIL_RANGES:-} ]] || exit 22
s=${range%-*} e=${range#*-}
tail -c +$(( s + 1 )) "$ZIP" | head -c $(( e - s + 1 )) > "$out"
"""


class FetchArtifactTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.t = Path(self.tmp.name)
        (self.t / "bin").mkdir()
        for name, text in (("gh", FAKE_GH), ("curl", FAKE_CURL)):
            (self.t / "bin" / name).write_text(text)
            (self.t / "bin" / name).chmod(0o755)
        self.zip = self.t / "art.zip"
        with zipfile.ZipFile(self.zip, "w", zipfile.ZIP_STORED) as z:
            z.writestr("outputs.jsonl", '"2026-03-17"\n')
            for i in range(5):
                z.writestr(f"{i:016x}.ltar", os.urandom(3000 + i))

    def tearDown(self):
        self.tmp.cleanup()

    def fetch(self, digest, parts="7", **extra):
        env = {**os.environ, "PATH": f"{self.t / 'bin'}:{os.environ['PATH']}", "ZIP": str(self.zip),
               "DIGEST": digest, "GH_TOKEN": "t", "GITHUB_REPOSITORY": "o/r", "RUNNER_TEMP": str(self.t),
               "FETCH_PARTS": parts, "FALLBACK": str(self.t / "fallback"), **extra}
        return subprocess.run(["bash", str(SCRIPT), "lake-full", "1", str(self.t / "out")],
                              capture_output=True, text=True, env=env)

    def test_ranges_reassemble_the_archive(self):
        # 7 ranges of an archive whose size 7 does not divide
        digest = "sha256:" + hashlib.sha256(self.zip.read_bytes()).hexdigest()
        r = self.fetch(digest)
        self.assertEqual(r.returncode, 0, r.stderr)
        with zipfile.ZipFile(self.zip) as z:
            for n in z.namelist():
                self.assertEqual((self.t / "out" / n).read_bytes(), z.read(n))
        self.assertEqual(sorted(p.name for p in self.t.iterdir() if p.name.startswith("fetch.")), [])

    def test_a_wrong_digest_falls_back_to_one_stream(self):
        r = self.fetch("sha256:" + "0" * 64)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("sha256 differs", r.stdout + r.stderr)
        self.assertTrue((self.t / "fallback").exists())
        self.assertFalse((self.t / "out").exists())  # nothing unpacked from the ranged copy

    def test_failing_ranges_fall_back_to_one_stream(self):
        digest = "sha256:" + hashlib.sha256(self.zip.read_bytes()).hexdigest()
        r = self.fetch(digest, parts="2", FAIL_RANGES="1", FETCH_RETRY_SLEEP="0")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("a range failed", r.stdout + r.stderr)
        self.assertTrue((self.t / "fallback").exists())


if __name__ == "__main__":
    unittest.main()
