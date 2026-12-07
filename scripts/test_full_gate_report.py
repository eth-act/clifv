import importlib.util, os, pathlib, tempfile, unittest
from unittest import mock

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("full_gate_report", HERE.parent / ".github/scripts/full-gate-report.py")
fgr = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fgr)


class DriftSection(unittest.TestCase):
    def test_peaks_base_accumulates(self):
        # the base table is the previous main run's artifact (PEAKS_BASE): its rows survive, a
        # drifted row is replaced by this run's measurement, a new module is added
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            base = t / "prev" / "lake-module-peaks.tsv"
            base.parent.mkdir()
            base.write_text("# header\nOnly.InBase\t1000\t50\nDrift.Slow\t1000\t50\nSteady\t2000\t100\n")
            sched = t / "shard-logs-w1-0" / "sched"
            sched.mkdir(parents=True)
            (sched / "sched.log").write_text(
                "10:00:00 done Drift.Slow rc=0 800s maxrss=1.0G cgpeak=0.9G anon=0.5G built -> ok\n"
                "10:00:00 done Steady rc=0 200s maxrss=2.0G cgpeak=1.9G anon=1.0G built -> ok\n"
                "10:00:00 done New.Mod rc=0 20s maxrss=3.0G cgpeak=2.9G built -> ok\n")
            with mock.patch.dict(os.environ, {"PEAKS_BASE": str(base), "TIME_SCALE": "2.0"}):
                res = fgr.drift_section(t, [sched])
            self.assertIn("1 drifted", "\n".join(res))
            self.assertEqual((t / "lake-module-peaks.tsv").read_text(),
                             "# header\nDrift.Slow\t1024\t400\t512\nNew.Mod\t3072\t10\n"
                             "Only.InBase\t1000\t50\nSteady\t2000\t100\t1024\n")

    def test_missing_peaks_base_reads_the_repository_table(self):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            sched = t / "sched"
            sched.mkdir()
            (sched / "sched.log").write_text("10:00:00 done FV.Arm.BitVec rc=0 1s maxrss=1.0G cgpeak=0.9G built -> ok\n")
            with mock.patch.dict(os.environ, {"PEAKS_BASE": str(t / "absent.tsv")}):
                fgr.drift_section(t, [sched])
            rows = (t / "lake-module-peaks.tsv").read_text().splitlines()
            self.assertGreater(len(rows), 1000)


if __name__ == "__main__":
    unittest.main()
