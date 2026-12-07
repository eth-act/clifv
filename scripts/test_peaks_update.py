import importlib.util, pathlib, tempfile, unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("peaks_update", HERE / "peaks-update.py")
pu = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pu)


class PeaksUpdate(unittest.TestCase):
    def test_drift_and_write(self):
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            table = t / "peaks.tsv"
            table.write_text("# header\nA\t1000\t62\nB\t8000\t100\nC\t2000\t300\n")
            sched = t / "sched"
            sched.mkdir()
            # A got much slower (the RuleArith5 case), B needs far more memory than recorded,
            # C is within noise, D has no record; E was only restored, not built
            (sched / "sched.log").write_text(
                "10:00:00 done A rc=0 912s maxrss=1.0G cgpeak=0.2G built -> ok\n"
                "10:00:00 done B rc=0 200s maxrss=20.0G cgpeak=19G built -> ok\n"
                "10:00:00 done C rc=0 700s maxrss=2.0G cgpeak=1G built -> ok\n"
                "10:00:00 done D rc=0 40s maxrss=3.0G cgpeak=1G built -> ok\n"
                "10:00:00 done E rc=0 1s maxrss=0.1G cgpeak=0.1G up-to-date -> ok\n")
            (sched / "B.time").write_text("Maximum resident set size (kbytes): 20971520\n")
            header, rows = pu.read_table(table)
            # CI units: seconds measured at time scale 2 (A: 912 s -> 456 s recorded)
            measured = {m: (mb, s / 2, anon) for m, (mb, s, anon) in pu.read_sched(sched).items()}
            kinds = {(k, m) for k, m, _, _ in pu.drift(rows, measured)}
            self.assertEqual(kinds, {("slower", "A"), ("memory", "B"), ("new", "D")})

    def test_collect_max_peak(self):
        # two shards build M; the second pages to swap and reads a lower RSS (CI, 2026-11-18:
        # StockMemoryIntegerAddress 11.1G and 9.1G)
        with tempfile.TemporaryDirectory() as t:
            dirs = []
            for i, (secs, rss) in enumerate([(160, "11.1"), (224, "9.1")]):
                d = pathlib.Path(t) / f"s{i}"
                d.mkdir()
                (d / "sched.log").write_text(f"10:00:00 done M rc=0 {secs}s maxrss={rss}G cgpeak=0.0G built -> ok\n")
                dirs.append(d)
            self.assertEqual(pu.collect(dirs, 2.0), {"M": (round(9.1 * 1024), 112.0, None)})
            self.assertEqual(pu.collect(dirs, 2.0, max_peak=True), {"M": (round(11.1 * 1024), 112.0, None)})

    def test_anon_column(self):
        # the scheduler's `anon=` (peak anonymous memory) becomes the table's 4th column; rows
        # without it keep 3 columns
        with tempfile.TemporaryDirectory() as t:
            t = pathlib.Path(t)
            (t / "sched.log").write_text("10:00:00 done M rc=0 10s maxrss=4.0G cgpeak=3.0G anon=2.5G built -> ok\n"
                                         "10:00:00 done N rc=0 10s maxrss=4.0G cgpeak=3.0G built -> ok\n")
            got = pu.read_sched(t)
            self.assertEqual(got, {"M": (4096, 10.0, 2560), "N": (4096, 10.0, None)})
            table = t / "peaks.tsv"
            table.write_text("# h\n" + "".join(pu.row_line(m, r) + "\n" for m, r in sorted(got.items())))
            self.assertEqual(table.read_text(), "# h\nM\t4096\t10\t2560\nN\t4096\t10\n")
            self.assertEqual(pu.read_table(table)[1], got)


if __name__ == "__main__":
    unittest.main()
