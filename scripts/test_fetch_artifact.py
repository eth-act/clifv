import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
import zipfile

SCRIPT = Path(__file__).resolve().parent.parent / ".github/scripts/fetch-artifact.sh"

FAKE_GH = """#!/usr/bin/env bash
echo "7 $(stat -c %s "$ZIP") $DIGEST"
"""
# the redirect to the signed URL, then byte ranges of $ZIP (`-r S-E -o FILE URL`)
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

    def fetch(self, digest, parts="7"):
        env = {**os.environ, "PATH": f"{self.t / 'bin'}:{os.environ['PATH']}", "ZIP": str(self.zip),
               "DIGEST": digest, "GH_TOKEN": "t", "GITHUB_REPOSITORY": "o/r", "RUNNER_TEMP": str(self.t),
               "FETCH_PARTS": parts}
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

    def test_a_wrong_digest_fails(self):
        r = self.fetch("sha256:" + "0" * 64)
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("sha256 differs", r.stdout + r.stderr)
        self.assertFalse((self.t / "out").exists())


if __name__ == "__main__":
    unittest.main()
