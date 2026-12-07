#!/usr/bin/env python3
"""Proof work in the import closure of executables (docs/ai/plan/PLAN_CI_OPT.md step 6).

usage: scripts/exe-closure.py [options] ROOT...

ROOT is an executable's root module (`root` of a `[[lean_exe]]` in lakefile.toml). For each root,
K is the set of modules its compiled code needs (scripts/shake/CodeRefs.lean: modules defining an
IR declaration reachable from `main`) and C its import closure in the current sources. The report
gives, per root and for the union of the roots:
  - the work of C, of C \\ K, and of the closure left if every import edge from a module of K to a
    module outside K were cut (the floor);
  - every import edge A -> B with A in K, B outside K, ranked by the work removed from the union's
    closure when that one edge is removed (--cut edges count as removed already);
  - with --greedy N, the first N edges of the greedy sequence (best edge, cut it, repeat).

Code sets: DIR/<ROOT>.json from --code-dir; a missing one is computed by running
`lake env lean --run scripts/shake/CodeRefs.lean` in --tree (a tree where ROOT is built) and kept
in DIR. Modules of the current sources outside the json's `modules` (the root's closure when
CodeRefs ran) are new, for example a `<B>Defs` split off since: they count as code modules.

Work: seconds per module from the --sched-log files (`done M rc=0 Ns ...` lines of
scripts/lake-serial-build.py, CI seconds as they are; the longest where shards built a module
more than once), else from the --profile tables
(scripts/lake-module-peaks.tsv by default) times --time-scale, else the median of the profile
seconds times --time-scale.
"""
import argparse, importlib.util, json, pathlib, re, statistics, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("lake_serial_build", HERE / "lake-serial-build.py")
lsb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lsb)

DONE = re.compile(r"^\S+ done (\S+) rc=0 (\d+)s .*\bbuilt\b")


def closure(imports, roots, cut=frozenset()):
    seen, todo = set(), [r for r in roots if r in imports]
    while todo:
        m = todo.pop()
        if m in seen:
            continue
        seen.add(m)
        todo.extend(d for d in imports[m] if (m, d) not in cut)
    return seen


def work(mods, secs):
    return sum(secs(m) for m in mods)


def code_edges(imports, mods, code):
    """Import edges A -> B inside `mods` with A a code module and B not."""
    return sorted((a, b) for a in mods if a in code for b in set(imports[a]) if b not in code)


def edge_gains(imports, roots, code, secs, cut=frozenset()):
    """[(work removed, A, B)] for every code edge of the closure, best first."""
    c = closure(imports, roots, cut)
    total = work(c, secs)
    rows = []
    for e in code_edges(imports, c, code):
        if e in cut:
            continue
        rows.append((total - work(closure(imports, roots, cut | {e}), secs), *e))
    return sorted(rows, key=lambda r: (-r[0], r[1], r[2]))


def floor(imports, roots, code):
    return closure(imports, roots, frozenset(code_edges(imports, imports, code)))


def greedy(imports, roots, code, secs, n, cut=frozenset()):
    """[(work removed, A, B, closure work after)] for the first n greedy cuts."""
    out = []
    for _ in range(n):
        rows = [r for r in edge_gains(imports, roots, code, secs, cut) if r[0] > 0]
        if not rows:
            break
        g, a, b = rows[0]
        cut = cut | {(a, b)}
        out.append((g, a, b, work(closure(imports, roots, cut), secs)))
    return out


def load_secs(profiles, logs, scale):
    prof = {m: s for m, (_, s) in lsb.load_profile(profiles).items()}
    ci = {}
    for p in logs:
        for line in pathlib.Path(p).read_text(errors="replace").splitlines():
            mm = DONE.match(line)
            if mm:
                ci[mm.group(1)] = max(ci.get(mm.group(1), 0.0), float(mm.group(2)))
    default = statistics.median(prof.values()) * scale if prof else 60.0

    def secs(m):
        if m in ci:
            return ci[m]
        if m in prof:
            return prof[m] * scale
        return default
    return secs


def code_set(root, code_dir, tree):
    f = code_dir / f"{root}.json"
    if not f.exists():
        subprocess.run(["lake", "env", "lean", "--run", str(HERE / "shake/CodeRefs.lean"), str(f), root],
                       cwd=tree, check=True)
    d = json.loads(f.read_text())
    return set(d["codeModules"]), set(d.get("modules", ()))


def parse_cut(s):
    a, sep, b = s.partition(":")
    if not sep:
        raise argparse.ArgumentTypeError(f"--cut wants A:B, got {s}")
    return a, b


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("roots", nargs="+", metavar="ROOT")
    ap.add_argument("--code-dir", type=pathlib.Path)
    ap.add_argument("--tree", type=pathlib.Path, default=HERE.parent)
    ap.add_argument("--src", type=pathlib.Path, default=HERE.parent, help="sources of the import graph")
    ap.add_argument("--profile", action="append", default=[])
    ap.add_argument("--sched-log", action="append", default=[])
    ap.add_argument("--time-scale", type=float, default=1.0)
    ap.add_argument("--cut", action="append", type=parse_cut, default=[])
    ap.add_argument("--top", type=int, default=40)
    ap.add_argument("--greedy", type=int, default=0)
    ap.add_argument("--json", type=pathlib.Path)
    a = ap.parse_args()

    _, _, imports = lsb.load_modules(a.src)
    secs = load_secs(a.profile or [a.src / "scripts/lake-module-peaks.tsv"], a.sched_log, a.time_scale)
    code_dir = a.code_dir or pathlib.Path(tempfile.mkdtemp(prefix="exe-closure-"))
    code_dir.mkdir(parents=True, exist_ok=True)
    cut = frozenset(a.cut)
    for e in sorted(cut):
        if e[1] not in imports.get(e[0], ()):
            sys.exit(f"--cut {e[0]}:{e[1]}: no such import")

    union, report = set(), {"roots": {}}
    h = lambda s: f"{s / 3600:7.2f} h"
    for r in a.roots:
        if r not in imports:
            sys.exit(f"{r}: not a module of {a.src}")
        k, known = code_set(r, code_dir, a.tree)
        c = closure(imports, [r])
        k |= {m for m in c if known and m not in known}
        union |= k
        cc = closure(imports, [r], cut)
        fl = floor(imports, [r], k)
        report["roots"][r] = {"code": len(k & c), "closure": len(c), "work_s": work(c, secs),
                              "cut_closure": len(cc), "cut_work_s": work(cc, secs),
                              "noncode_work_s": work(cc - k, secs), "floor": len(fl), "floor_work_s": work(fl, secs)}
        x = report["roots"][r]
        print(f"{r}: code {x['code']}, closure {len(c)} mods {h(x['work_s'])}"
              + (f", after cuts {len(cc)} mods {h(x['cut_work_s'])}" if cut else "")
              + f", non-code {h(x['noncode_work_s'])}, floor {len(fl)} mods {h(x['floor_work_s'])}")
    c = closure(imports, a.roots, cut)
    fl = floor(imports, a.roots, union)
    print(f"union: code {len(union & c)}, closure {len(c)} mods {h(work(c, secs))}, "
          f"floor {len(fl)} mods {h(work(fl, secs))}")
    rows = edge_gains(imports, a.roots, union, secs, cut)
    report["edges"] = [{"removed_s": g, "from": x, "to": y} for g, x, y in rows]
    print(f"\n{len(rows)} code edges; top {a.top} by work removed from the union closure:")
    for g, x, y in rows[:a.top]:
        print(f"{h(g)}  {x} -> {y}")
    if a.greedy:
        seq = greedy(imports, a.roots, union, secs, a.greedy, cut)
        report["greedy"] = [{"removed_s": g, "from": x, "to": y, "closure_work_s": w} for g, x, y, w in seq]
        print(f"\ngreedy sequence:")
        for g, x, y, w in seq:
            print(f"{h(g)}  -> {h(w)}  {x} -> {y}")
    if a.json:
        a.json.write_text(json.dumps(report, indent=1) + "\n")


if __name__ == "__main__":
    main()
