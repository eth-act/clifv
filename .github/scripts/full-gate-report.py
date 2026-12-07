#!/usr/bin/env python3
"""Markdown report of a full-gate run (.github/workflows/full-gate.yml) for the job summary and
the continuous-gate issue.

usage: full-gate-report.py REPORT_DIR      (env NEEDS: toJSON(needs) of the report job;
                                            PEAKS_BASE: base timing table, see drift_section)

REPORT_DIR holds the downloaded artifacts: gate-*/summary.txt (one line per gate),
shard-logs-w<W>-<S>/sched/sched.log and shard-logs-exes/sched/sched.log (scheduler logs), and
ci-plan/ci-plan.json and ci-plan/exes-plan.json (the plans of the waves and of job exes).
The first line is `**Result: GREEN …` iff every build and gate job succeeded (or was skipped
because there was nothing to build), and the std line (`cargo-fv-std`, #1040: the weekly run and
runs dispatched with `std`) succeeded or did not run.
"""
import importlib.util, json, os, pathlib, re, sys

GATES = ["assemble", "exes", "audit", "crate-proofs", "crate-proofs-fresh", "float-spec", "e2e", "runtime",
         "cargo-fv", "cargo-fv-deps", "cargo-fv-deps-verdict"]
BUILD = ["plan", "wave1", "wave2", "wave3", "wave4"]
# runs only in the weekly run and on request (full-gate.yml, input `std`): skipped otherwise
WEEKLY = ["cargo-fv-std"]


def main():
    rep = pathlib.Path(sys.argv[1])
    needs = json.loads(os.environ.get("NEEDS", "{}"))
    res = {k: v.get("result", "?") for k, v in needs.items()}
    green = all(res.get(k) in ("success", "skipped") for k in BUILD) and \
        all(res.get(k) == "success" for k in GATES) and \
        all(res.get(k, "skipped") in ("success", "skipped") for k in WEEKLY)
    sha = os.environ.get("GITHUB_SHA", "?")
    run = (f"{os.environ.get('GITHUB_SERVER_URL', '')}/{os.environ.get('GITHUB_REPOSITORY', '')}"
           f"/actions/runs/{os.environ.get('GITHUB_RUN_ID', '')}")
    out = [f"**Result: {'GREEN' if green else 'RED'}** — full gate (CI) on `{sha[:8]}` "
           f"({os.environ.get('GITHUB_EVENT_NAME', '?')}, {os.environ.get('GITHUB_REF_NAME', '?')}): {run}",
           "", "| job | result |", "|---|---|"]
    out += [f"| {k} | {res.get(k, '-')} |" for k in BUILD + GATES + WEEKLY]
    out += ["", "Gate lines:", "```"]
    for f in sorted(rep.glob("gate-*/summary.txt")):
        out += [l for l in f.read_text().splitlines() if l.strip()]
    out += ["```"]

    plan_f = rep / "ci-plan" / "ci-plan.json"
    if plan_f.exists():
        plan = json.loads(plan_f.read_text())
        waves = [w for w in plan["waves"] if w]
        out += ["", f"Build plan: {plan['planned']} modules "
                f"({'all' if plan['all'] else 'changed since ' + str(plan['base'])[:8] + ' and importers'}), "
                f"{' + '.join(str(len(w)) for w in waves) or 'no'} shards, "
                f"estimate {plan['estimate_s'] / 3600:.2f} h."]
    exes_f = rep / "ci-plan" / "exes-plan.json"
    if exes_f.exists():
        plan = json.loads(exes_f.read_text())
        out += [f"Executables (job exes, one runner): {plan['planned']} modules "
                f"({'all' if plan['all'] else 'changed since ' + str(plan['base'])[:8] + ' and importers'}), "
                f"estimate {plan['estimate_s'] / 3600:.2f} h."]
    shards, mods = [], []
    for log in sorted(rep.glob("shard-logs-*/sched/sched.log")):
        name = log.parent.parent.name.removeprefix("shard-logs-")
        text = log.read_text(errors="replace")
        end = re.findall(r"END (\d+)/(\d+) ok, (\d+) built, wall ([\d.]+) min", text)
        if end:
            ok, n, built, wall = end[-1]
            shards.append((float(wall), f"{name}: {built} built, {ok}/{n} ok, {float(wall):.0f} min"))
        for m, secs, rss in re.findall(r"done (\S+) rc=0 (\d+)s maxrss=([\d.]+)G(?: \S+=\S+)* built", text):
            mods.append((m, int(secs), float(rss)))
    if shards:
        shards.sort(reverse=True)
        out += ["", "<details><summary>Shards (scheduler wall time)</summary>", "", "```"]
        out += [s for _, s in shards] + ["```", "", "</details>"]
    if mods:
        out += ["", "<details><summary>Heaviest modules on the runners</summary>", "", "```"]
        for m, secs, rss in sorted(mods, key=lambda x: -x[2])[:12]:
            out.append(f"{rss:5.1f}G {secs:6d}s {m}")
        out += ["--- longest", *(f"{rss:5.1f}G {secs:6d}s {m}"
                                 for m, secs, rss in sorted(mods, key=lambda x: -x[1])[:8])]
        out += ["```", "", "</details>"]
    out += drift_section(rep, sorted(p.parent for p in rep.glob("shard-logs-*/sched/sched.log")))
    print("\n".join(out))
    return 0


def drift_section(rep, scheds):
    """Modules whose runner time or memory drifted from the base table (scripts/peaks-update.py,
    in table units: runner seconds / FULL_GATE_TIME_SCALE, FV.Opt.Proof.* a further / 1.5 as in
    the plan), and REPORT_DIR/lake-module-peaks.tsv: the base table with those rows and the new
    modules replaced by this run's measurements. The base table is the file env PEAKS_BASE names
    (the previous main run's `lake-module-peaks` artifact, so the table accumulates across runs)
    when it exists, else scripts/lake-module-peaks.tsv."""
    if not scheds:
        return []
    root = pathlib.Path(__file__).resolve().parent.parent.parent
    spec = importlib.util.spec_from_file_location("peaks_update", root / "scripts/peaks-update.py")
    pu = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(pu)
    ts = float(os.environ.get("TIME_SCALE") or 2.0)
    base = pathlib.Path(os.environ.get("PEAKS_BASE") or root / "scripts/lake-module-peaks.tsv")
    if not base.is_file():
        base = root / "scripts/lake-module-peaks.tsv"
    header, rows = pu.read_table(base)
    # several shards build the same module; one paging to swap reads a lower RSS
    meas = pu.collect(scheds, ts, [("FV.Opt.Proof.", 1.5)], max_peak=True)
    found = pu.drift(rows, meas)
    # the anon peak (--mem-model anon) is recorded for every module built, drifted or not
    for m, (_, _, anon) in meas.items():
        if anon is not None and m in rows:
            rows[m] = (*rows[m][:2], anon)
    for _, m, _, _ in found:
        rows[m] = (meas[m][0], max(1.0, round(meas[m][1])), meas[m][2])
    (rep / "lake-module-peaks.tsv").write_text(
        "\n".join(header + [pu.row_line(m, r) for m, r in sorted(rows.items())]) + "\n")
    shown = [pu.fmt(*f) for f in found if f[0] != "new"]
    new = sum(1 for f in found if f[0] == "new")
    res = ["", f"Timing table: {len(meas)} modules built, {len(shown)} drifted (2x and 60 s or 1 GB), "
           f"{new} without a record; refreshed table in the `lake-module-peaks` artifact."]
    if shown:
        res += ["", "<details><summary>Timing-table drift</summary>", "", "```", *shown, "```",
                "", "</details>"]
    return res


if __name__ == "__main__":
    sys.exit(main())
