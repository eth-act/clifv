#!/usr/bin/env python3
"""Split a Lake build into waves of parallel CI shards (.github/workflows/full-gate.yml).

usage: scripts/ci-build-plan.py [options] [TARGET...] [--targets-file PATH]

TARGET as in scripts/lake-serial-build.py (a library name, a module, or a prefix ending in `.`);
--targets-file adds one per line (the workflow's .github/scripts/lean-targets.sh output).
With --base SHA (the commit whose complete build the CI cache holds), only modules whose source
differs from SHA, and their importers, are planned: Lake restores every other module from the
cache. Without --base, or when lakefile.toml / lean-toolchain / lake-manifest.json differ, all of
them are planned. With --missing FILE (the modules a partial baseline build lacks, written by the
full gate's assemble job when some modules failed), those and their importers are planned too.
With --explicit-base (the baseline is a run named by hand, the workflow's `base-run`), there is no
plan if a file that modules may read without Lake tracing it differs from SHA (untraced_inputs).
A module that reads a file while it elaborates (scripts/elab-inputs.py, READERS) is planned, with
its importers, when that file differs from SHA (#1012). Lake itself still restores such a module
from the cache (its trace does not hold the file): the plan shows it, and the gate line
`scripts/elab-inputs.py check` is what elaborates it again, on every run.

Waves run one after another; the shards of a wave run in parallel on separate runners. A module
belongs to the wave in which its earliest possible start (longest recorded-seconds import path
within the planned set) falls. A shard of a wave builds some of the wave's sinks (modules no other
module of the wave imports) with their imports from the same wave, so shards of one wave never
wait for each other (an import shared by several shards is built in each; where Lean's output
differs between those builds, scripts/lake-unstage.py picks one). Earlier waves' modules
come from the earlier waves' cache artifacts. The wave cut candidates are every combination of up
to --waves - 1 cut points, taken from fractions of the critical path and from the times just after
the 10 most expensive shared imports (hubs) finish (so a hub is built once in an earlier wave, not
in every shard of a later one); above --max-cut-candidates, those whose waves' critical-path
lengths differ least are kept. The sinks of each wave are packed into shards in several ways:
balanced (the wave as short as the packing's estimate allows), and by closure overlap (each sink
joins the shard that has to build least of its imports on top, within that length or somewhat
more; then sinks move to shards that need less of their imports built again), so that fewer shards
build a shared import. Each packing is simulated with the recorded per-module peaks and seconds
(the --profile TSVs, later ones overriding earlier ones; a module without a record costs its row
in scripts/lake-module-peaks.tsv, else the median recorded seconds of its library) and the
scheduler limits CI uses (lake-serial-build.py --budget/--heavy/--max-jobs/--mem-model); of the
plans (cuts and a packing per wave) at most --estimate-slack slower than the fastest, the one
that builds the least module runner time in all is written. A plan of at most
--single-shard-max serial runner seconds is one shard in one wave.

Output (--out): JSON {"base", "all", "planned", "estimate_s", "waves": [[{"modules": [...],
"estimate_s"}, ...], ...]} with exactly --waves entries (later ones may be empty; with
--align-last, earlier ones: the last planned wave is always wave --waves, so a job that needs the
waves before it starts while the last planned wave builds). With --github-output, also appends
`waveN=[0,1,...]` (shard indices for a job matrix), `planned=N` and `estimate=H.Hh` to
$GITHUB_OUTPUT.
"""
import argparse, bisect, collections, heapq, importlib.util, itertools, json, math, os, pathlib, statistics, subprocess, sys, tomllib

GiB = 1024 ** 3
HERE = pathlib.Path(__file__).resolve().parent
_spec = importlib.util.spec_from_file_location("lake_serial_build", HERE / "lake-serial-build.py")
lsb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(lsb)
_spec = importlib.util.spec_from_file_location("elab_inputs", HERE / "elab-inputs.py")
elab_inputs = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(elab_inputs)

GLOBAL_INPUTS = {"lakefile.toml", "lean-toolchain", "lake-manifest.json"}


# lean_exe keys that affect only the executable's link, not how any module is compiled
EXE_LINK_KEYS = {"name", "root", "exeName", "supportInterpreter", "moreLinkArgs"}


def lakefile_modules_same(root, base):
    """True if lakefile.toml differs from `base` only in lean_exe entries that set no compile
    options: adding an executable (most lakefile edits) leaves every module's build unchanged,
    and its root module is planned like any other changed or added file."""
    old = subprocess.run(["git", "show", f"{base}:lakefile.toml"], cwd=root,
                         capture_output=True, text=True)
    if old.returncode != 0:
        return False
    try:
        a, b = tomllib.loads(old.stdout), tomllib.loads((root / "lakefile.toml").read_text())
    except tomllib.TOMLDecodeError:
        return False
    exes = a.pop("lean_exe", []) + b.pop("lean_exe", [])
    if any(set(e) - EXE_LINK_KEYS for e in exes):
        return False
    if a == b:
        print(f"lakefile.toml changed since {base} only in lean_exe entries: planning changed "
              f"modules only", file=sys.stderr)
        return True
    return False


# Lake does not trace the files a module reads while it elaborates (FVTest/Isle/oracle/*, the
# corpus files those name, the ISLE sources of the Wasmtime pin; #1012), so a build whose
# baseline differs in one of them alone restores the old result. With a baseline named by hand
# (--explicit-base, the workflow's `base-run`) the plan therefore refuses every changed path
# (old names of moved or removed files included) that is neither a module source nor under one
# of these directories: the workflow, the documents, the Rust tools, the examples, the generated
# crate proofs, and scripts/ apart from the Wasmtime pin. No module reads them while it is built
# (the libraries' sources name rust/target/release/lean-regalloc and crate-proofs/Crates, both
# in executables' `main`); a module that starts to must take its directory out of this list.
NO_BUILD_INPUT = (".github/", "docs/", "crate-proofs/", "rust/", "examples/", "scripts/")
UNTRACED_SCRIPTS = {"scripts/fetch-third-party.sh"}


def untraced_inputs(files):
    """Of `files` (repository paths that are no module source), those a module build may read."""
    return sorted(f for f in files
                  if f in UNTRACED_SCRIPTS
                  or not (f.startswith(NO_BUILD_INPUT) or ("/" not in f and f.endswith(".md"))))


def linked_from_outside(root, files):
    """Of `files` (changed paths under NO_BUILD_INPUT), those a tracked symbolic link outside
    these directories leads to (the link is the file or a directory above it): a module can read
    them under the link's name. As `FILE (through LINK)`."""
    r = subprocess.run(["git", "ls-files", "-s", "-z"], cwd=root, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"git ls-files failed ({r.stderr.strip()}): no plan on a named baseline")
    links = [e.split("\t", 1)[1] for e in filter(None, r.stdout.split("\0")) if e.startswith("120000 ")]
    out = []
    for link in untraced_inputs(links):
        target = (root / link).resolve()
        for f in files:
            p = (root / f).resolve()
            if target == p or target in p.parents:
                out.append(f"{f} (through {link})")
    return sorted(out)


def changed_modules(root, base, libs, mods, explicit=False):
    """Modules whose source, or a file they read while they elaborate (scripts/elab-inputs.py),
    differs between `base` and HEAD, or None if everything is stale.
    With `explicit` (a baseline named by hand), exits if a possible untraced input differs."""
    # --no-renames: a file moved away is a changed (deleted) path too, not only its new name
    r = subprocess.run(["git", "diff", "--name-only", "--no-renames", "-z", base, "HEAD", "--"],
                       cwd=root, capture_output=True, text=True)
    if r.returncode != 0:
        if explicit:
            sys.exit(f"git diff {base} failed ({r.stderr.strip()}): no plan on a named baseline")
        print(f"git diff {base} failed ({r.stderr.strip()}): planning everything", file=sys.stderr)
        return None
    by_path = {p.resolve(): m for m, p in mods.items()}
    out, files = set(), []
    for f in filter(None, r.stdout.split("\0")):
        if f == "lakefile.toml" and lakefile_modules_same(root, base):
            continue
        if f in GLOBAL_INPUTS:
            print(f"{f} changed since {base}: planning everything", file=sys.stderr)
            return None
        files.append(f)
        m = by_path.get((root / f).resolve())
        if m:
            out.add(m)
    # old names included (--no-renames): a fixture moved away is a changed input of its reader
    readers = sorted(elab_inputs.readers_of(files) & mods.keys())
    if readers:
        print(f"{len(readers)} module(s) read a file while they elaborate that changed since {base}: "
              f"{' '.join(readers)} (planned with their importers; `scripts/elab-inputs.py check` "
              f"elaborates them again)", file=sys.stderr)
        out.update(readers)
    if explicit:
        # the module sources by their own names: a changed path that only leads to one (a
        # symbolic link) plans that module, and is still a changed file that is no module source
        sources = {os.path.relpath(p, root) for p in mods.values()}
        other = [f for f in files if f not in sources]
        bad = untraced_inputs(other)
        bad += linked_from_outside(root, [f for f in other if f not in bad])
        if bad:
            sys.exit(f"the named baseline {base} differs in {len(bad)} file(s) a module build may "
                     f"read without Lake tracing them: {' '.join(bad[:20])}\n"
                     f"its build cannot be the baseline: run without base-run")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("targets", nargs="*")
    ap.add_argument("--targets-file", metavar="PATH",
                    help="more targets, one per line (blank lines ignored), after the positional ones")
    ap.add_argument("--root", default=".")
    ap.add_argument("--base", help="commit whose build the cache holds (default: none, plan all)")
    ap.add_argument("--explicit-base", action="store_true",
                    help="--base was named by hand (the workflow's base-run), not found among "
                         "the runs of main or of this branch: fail if a file that a module "
                         "build may read untraced differs from it")
    ap.add_argument("--missing", metavar="FILE",
                    help="modules the --base build lacks (whitespace-separated): planned with "
                         "their importers even if their sources did not change")
    ap.add_argument("--shards", type=int, default=16, help="max shards per wave")
    ap.add_argument("--waves", type=int, default=3, help="number of wave jobs in the workflow")
    ap.add_argument("--align-last", action="store_true",
                    help="leave the first waves empty, not the last: the last planned wave is wave --waves")
    ap.add_argument("--wave-overhead", type=float, default=150,
                    help="seconds a wave costs besides building (runner start, restore, upload)")
    ap.add_argument("--max-cut-candidates", type=int, default=300,
                    help="simulate at most this many wave cut candidates, those whose waves' "
                         "critical-path lengths differ least (0: all)")
    ap.add_argument("--estimate-slack", type=float, default=0.03,
                    help="take the plan that builds least among those whose estimate is at most "
                         "this fraction above the fastest's")
    ap.add_argument("--single-shard-max", type=float, default=2700,
                    help="a plan of at most this many serial runner seconds is one shard in one wave")
    ap.add_argument("--budget", default="15G")
    ap.add_argument("--heavy", default="12G")
    ap.add_argument("--max-jobs", type=int, default=3)
    ap.add_argument("--margin", type=float, default=1.0)
    ap.add_argument("--min-cap", default="3G")
    ap.add_argument("--default-cap", default="6G")
    ap.add_argument("--default-secs", type=float, default=60,
                    help="seconds of a module without a record in the profiles or in "
                         "scripts/lake-module-peaks.tsv, when its library has no record either "
                         "(otherwise: the median recorded seconds of its library)")
    ap.add_argument("--mem-model", choices=("rss", "anon"), default="rss",
                    help="caps as lake-serial-build.py --mem-model computes them")
    ap.add_argument("--time-scale", type=float, default=1.0,
                    help="runner seconds per recorded second (recorded on the agents' machine)")
    ap.add_argument("--prefix-scale", action="append", default=[], metavar="PREFIX=F",
                    help="modules starting with PREFIX run F times slower than --time-scale says "
                         "(repeatable; longest match wins)")
    ap.add_argument("--ram", default="0",
                    help="runner RAM; a module whose recorded peak exceeds it pages to swap, and "
                         "its estimate grows by --swap-penalty per GiB above (0: no penalty)")
    ap.add_argument("--swap-penalty", type=float, default=1.8,
                    help="extra runner seconds per recorded second and GiB above --ram (GitHub "
                         "runner, 16 GB + 24 GB swap: StockCmpWithFlags, 23.6 GB peak, ran "
                         "27-45x longer, median 31.6x, at time scale 2)")
    ap.add_argument("--profile", action="append")
    ap.add_argument("--out", default="ci-plan.json")
    ap.add_argument("--github-output", action="store_true")
    a = ap.parse_args()

    root = pathlib.Path(a.root).resolve()
    libs, mods, imports = lsb.load_modules(root)
    prof = lsb.load_profile(a.profile or [root / "scripts/lake-module-peaks.tsv"])
    # a module without a record in the profiles: its row in the committed table, else the
    # median recorded seconds of its library (a flat default made chains of trivial unrecorded
    # modules the critical path)
    table = lsb.load_profile([root / "scripts/lake-module-peaks.tsv"])
    lib_secs = collections.defaultdict(list)
    for m, r in prof.items():
        lib_secs[m.split(".", 1)[0]].append(r[1])
    lib_median = {l: statistics.median(v) for l, v in lib_secs.items()}
    if a.targets_file:
        a.targets += [t for t in (l.strip() for l in pathlib.Path(a.targets_file).read_text().splitlines()) if t]
    if not a.targets:
        sys.exit("no targets (positional or --targets-file)")
    budget, heavy = lsb.size(a.budget), lsb.size(a.heavy)
    min_cap, default_cap = lsb.size(a.min_cap), lsb.size(a.default_cap)

    roots = set()
    for t in a.targets:
        if t in libs:
            roots |= {m for m in mods if m == t or m.startswith(t + ".")}
        elif t.endswith("."):
            roots |= {m for m in mods if m.startswith(t)}
        elif t in mods:
            roots.add(t)
        else:
            sys.exit(f"unknown target {t}")
    want, stack = set(), list(roots)
    while stack:
        m = stack.pop()
        if m not in want:
            want.add(m)
            stack.extend(imports[m])

    if a.explicit_base and not a.base:
        sys.exit("--explicit-base needs --base")
    changed = changed_modules(root, a.base, libs, mods, a.explicit_base) if a.base else None
    if changed is not None and a.missing:
        missing = set(pathlib.Path(a.missing).read_text().split()) & set(mods)
        print(f"{len(missing)} modules missing from the build of {a.base}", file=sys.stderr)
        changed |= missing
    if changed is None:
        planned = set(want)
    else:
        rdeps = collections.defaultdict(list)
        for m in want:
            for d in imports[m]:
                rdeps[d].append(m)
        planned, stack = set(), [m for m in changed if m in want]
        while stack:
            m = stack.pop()
            if m not in planned:
                planned.add(m)
                stack.extend(rdeps[m])

    ram = lsb.size(a.ram)
    rec = {m: prof.get(m) or table.get(m) for m in planned}
    peak = {m: rec[m][0] if rec[m] else 0 for m in planned}
    prefix_scale = sorted(((p, float(x)) for p, x in (s.split("=", 1) for s in a.prefix_scale)),
                          key=lambda px: -len(px[0]))

    def scale(m):
        return a.time_scale * next((f for p, f in prefix_scale if m.startswith(p)), 1.0)

    def rec_secs(m):
        return rec[m][1] if rec[m] else lib_median.get(m.split(".", 1)[0], a.default_secs)

    secs = {m: scale(m) * rec_secs(m)
               * (1 + a.swap_penalty * max(0, peak[m] - ram) / GiB if ram else 1) for m in planned}
    caps = {m: lsb.est_cap(rec[m], a.margin, min_cap, default_cap, mem_model=a.mem_model)
            for m in planned}
    deps = {m: [d for d in imports[m] if d in planned] for m in planned}
    rdeps = {m: [] for m in planned}
    for m in planned:
        for d in deps[m]:
            rdeps[d].append(m)
    order = []  # topological (imports first)
    indeg = {m: len(deps[m]) for m in planned}
    q = sorted(m for m in planned if indeg[m] == 0)
    while q:
        m = q.pop()
        order.append(m)
        for r in rdeps[m]:
            indeg[r] -= 1
            if indeg[r] == 0:
                q.append(r)
    est = {}
    for m in order:
        est[m] = max((est[d] + secs[d] for d in deps[m]), default=0.0)
    tail = {}
    for m in reversed(order):
        tail[m] = secs[m] + max((tail[r] for r in rdeps[m]), default=0.0)
    cp = max((est[m] + secs[m] for m in planned), default=0.0)
    pos = {m: i for i, m in enumerate(order)}

    # a module whose cap fits a runner's budget split over its job slots runs beside
    # --max-jobs others; a heavier one counts as running alone
    weight = {m: secs[m] / (1 if caps[m] > budget / a.max_jobs else a.max_jobs) for m in planned}

    def work(ms):
        return sum(map(weight.__getitem__, ms))

    heavies = {m for m in planned if peak[m] > heavy or caps[m] > budget}
    is_heavy = heavies.__contains__

    def simulate(todo):
        """Wall seconds of lake-serial-build.py on `todo` (imports outside it are built)."""
        indeg = {m: sum(1 for d in deps[m] if d in todo) for m in todo}
        ready = [(-tail[m], m) for m in todo if indeg[m] == 0]
        heapq.heapify(ready)
        t, run, used = 0.0, [], 0
        while ready or run:
            # one heavy module at a time, holding its cap in the budget (above it: alone)
            solo = any(is_heavy(x) for _, x in run)
            skipped = []
            while ready and len(run) < a.max_jobs:
                item = heapq.heappop(ready)
                m = item[1]
                if is_heavy(m) and solo:
                    skipped.append(item)
                    continue
                if used + caps[m] > budget and run:
                    skipped.append(item)
                    if is_heavy(m):
                        break  # it keeps its turn (the scheduler reserves the budget for it)
                    continue
                heapq.heappush(run, (t + secs[m], m)); used += caps[m]
                solo = solo or is_heavy(m)
            for item in skipped:
                heapq.heappush(ready, item)
            e, m = heapq.heappop(run)
            t, used = e, used - caps[m]
            for r in rdeps[m]:
                if r in indeg:
                    indeg[r] -= 1
                    if indeg[r] == 0:
                        heapq.heappush(ready, (-tail[r], r))
        return t

    by_est = sorted(planned, key=lambda m: (est[m], m))
    est_sorted = [est[m] for m in by_est]
    wave_memo = {}

    def wave(lo, hi):
        """Packings of the wave holding by_est[lo:hi] (the modules with c0 <= est < c1) into
        shards, as [(shards [(modules, simulated seconds)], longest shard, built seconds)];
        memoized, since cut candidates share waves."""
        if (lo, hi) in wave_memo:
            return wave_memo[lo, hi]
        wm = set(by_est[lo:hi])
        sinks = [m for m in wm if not any(r in wm for r in rdeps[m])]
        clos, path = {}, {}
        for s in sinks:
            c, st = set(), [s]
            while st:
                x = st.pop()
                if x not in c:
                    c.add(x)
                    st.extend(d for d in deps[x] if d in wm)
            clos[s] = c
            longest = {}
            for x in sorted(c, key=pos.get):
                longest[x] = secs[x] + max((longest[d] for d in deps[x] if d in c), default=0)
            path[s] = longest[s]
        sinks.sort(key=lambda s: (-sum(secs[x] for x in clos[s]), s))

        def pack(limit):
            """Greedy, biggest sinks first. limit None: join the shard whose estimate (longest
            import path, or work spread over the slots a runner's memory allows) grows least,
            as long as that does not raise the wave's longest shard; otherwise open a new
            shard. limit T: join, of the shards whose estimate stays at most T, the one that
            has to build the least of the sink's closure on top (an import several shards
            need is built in each); open a new shard only when none has room."""
            shards = []  # [modules, work, longest path, sinks]
            for s in sinks:
                best = fit = None
                for i, (ms, w, lp, _) in enumerate(shards):
                    add = work(clos[s] - ms)
                    cost = max(w + add, lp, path[s])
                    if best is None or cost < best[0]:
                        best = (cost, i, w + add)
                    if limit is not None and cost <= limit and (fit is None or (add, cost) < fit[:2]):
                        fit = (add, cost, i, w + add)
                if fit:
                    best = fit[1:]
                elif best is None or len(shards) < a.shards and (
                        limit is not None or best[0] > max(max(w, lp) for _, w, lp, _ in shards)):
                    shards.append([set(clos[s]), work(clos[s]), path[s], [s]])
                    continue
                ms, _, lp, ss = shards[best[1]]
                ms |= clos[s]
                shards[best[1]] = [ms, best[2], max(lp, path[s]), ss + [s]]
            if limit is not None:
                refine(shards, limit)
            return [sh for sh in shards if sh[3]]

        def refine(shards, limit):
            """Move a sink to another shard when that shard builds less of its closure on top
            than its own shard builds for it alone, and stays within `limit`."""
            cnt = [collections.Counter(x for s in ss for x in clos[s]) for _, _, _, ss in shards]
            where = {s: i for i, sh in enumerate(shards) for s in sh[3]}
            for _ in range(2):
                moved = False
                for s in reversed(sinks):
                    i = where[s]
                    own = [x for x in clos[s] if cnt[i][x] == 1]
                    rem = work(own)
                    best = None
                    for j, (ms, w, lp, _) in enumerate(shards):
                        if j == i or not shards[j][3]:
                            continue
                        add = work(clos[s] - ms)
                        if add < rem and max(w + add, lp, path[s]) <= limit and (best is None or add < best[0]):
                            best = (add, j)
                    if best is None:
                        continue
                    add, j = best
                    cnt[i].subtract(clos[s])
                    for x in own:
                        del cnt[i][x]
                    cnt[j].update(clos[s])
                    src, dst = shards[i], shards[j]
                    src[0].difference_update(own)
                    src[3].remove(s)
                    src[1] -= rem
                    src[2] = max((path[r] for r in src[3]), default=0.0)
                    dst[0] |= clos[s]
                    dst[1] += add
                    dst[2] = max(dst[2], path[s])
                    dst[3].append(s)
                    where[s] = j
                    moved = True
                if not moved:
                    break

        # the balanced packing sets the wave's length; packing to that length by closure
        # overlap builds the shared imports in fewer shards, on fewer runners, sometimes a
        # little longer (the simulation, not the packing's estimate, says), and so does
        # packing to somewhat more than that length: all are options
        res, seen, sims = [], set(), {}
        balanced = pack(None)
        lim = max(max(w, lp) for _, w, lp, _ in balanced)
        for shards in balanced, *(pack(lim * f) for f in (1.0, 1.15, 1.3)):
            keys = [frozenset(ms) for ms, _, _, _ in shards]
            if frozenset(keys) in seen:
                continue
            seen.add(frozenset(keys))
            sim = [(ms, sims[k] if k in sims else sims.setdefault(k, simulate(ms)))
                   for (ms, _, _, _), k in zip(shards, keys)]
            res.append((sim, max(t for _, t in sim), sum(secs[x] for ms, _ in sim for x in ms)))
        wave_memo[lo, hi] = res
        return res

    def bounds(cuts):
        """The index ranges of by_est that the waves of `cuts` hold (empty waves left out)."""
        idx = [bisect.bisect_left(est_sorted, c) for c in cuts] + [len(by_est)]
        return tuple((lo, hi) for lo, hi in zip(idx, idx[1:]) if lo < hi)

    def split(cuts):
        """[(estimate, built seconds, waves)] for each choice of a packing per wave of `cuts`."""
        return [(sum(t + a.wave_overhead for _, t, _ in ch), sum(b for _, _, b in ch), [w for w, _, _ in ch])
                for ch in itertools.product(*(wave(lo, hi) for lo, hi in bounds(cuts)))]

    best = None
    serial = sum(secs.values())
    if planned and serial <= a.single_shard_max:
        # a small change: one runner builds it all, without a second wave's start-up
        t = simulate(planned)
        best = (t + a.wave_overhead, [[(set(planned), t)]], [0.0])
    elif planned:
        # cut points: fractions of the critical path, and just after each of the most expensive
        # shared imports (hubs) finishes, so that it lands in the earlier wave and its importers
        # in later ones instead of being built in every shard that needs it
        nimp = collections.Counter(d for m in planned for d in deps[m])
        hubs = sorted((m for m in planned if secs[m] >= 120 and nimp[m] >= 3),
                      key=lambda m: (-secs[m] * nimp[m], m))[:10]
        grid = [0.15, 0.25, 0.35, 0.45, 0.55, 0.65, 0.75]
        pts = sorted({round(f * cp) for f in grid}
                     | {math.floor(est[h] + secs[h]) for h in hubs if 0 < est[h] + secs[h] < cp})
        cands = {bounds([0.0]): [0.0]}  # by the waves they make: candidates making equal waves are one
        for k in range(1, a.waves):
            for c in itertools.combinations(pts, k):
                cands.setdefault(bounds([0.0, *c]), [0.0, *c])
        cands = list(cands.values())
        print(f"{len(cands)} wave cut candidates ({len(hubs)} hubs)", file=sys.stderr)
        if a.max_cut_candidates and len(cands) > a.max_cut_candidates:
            def imbalance(cuts):
                lens = [y - x for x, y in zip(cuts, cuts[1:] + [cp])]
                return max(lens) - min(lens)
            cands = sorted(cands, key=lambda c: (imbalance(c), c))[:a.max_cut_candidates]
        # the fastest plan, or one at most --estimate-slack slower that builds less in all
        plans = [(total, built, waves, cuts) for cuts in cands if len(bounds(cuts)) <= a.waves
                 for total, built, waves in split(cuts)]
        fastest = min(p[0] for p in plans)
        total, _, waves, cuts = min((p for p in plans if p[0] <= fastest * (1 + a.estimate_slack)),
                                    key=lambda p: (p[1], p[0]))
        best = (total, waves, cuts)
    total, waves, cuts = best if best else (0.0, [], [])
    pad = [[] for _ in range(a.waves - len(waves))]
    planned_waves = [[{"modules": sorted(ms), "estimate_s": round(t)} for ms, t in w] for w in waves]
    plan = {
        "base": a.base, "all": changed is None, "planned": len(planned),
        "estimate_s": round(total), "critical_path_s": round(cp),
        "serial_s": round(sum(secs.values())),
        "waves": pad + planned_waves if a.align_last else planned_waves + pad,
    }
    pathlib.Path(a.out).write_text(json.dumps(plan, indent=1) + "\n")
    print(f"{len(planned)} of {len(want)} modules planned "
          f"({'all' if changed is None else f'{len(changed)} changed since {a.base}'}); "
          f"critical path {cp / 3600:.2f} h, serial {sum(secs.values()) / 3600:.2f} h (recorded)")
    for i, w in enumerate(plan["waves"]):
        if w:
            print(f"wave {i + 1}: {len(w)} shards, {sum(len(s['modules']) for s in w)} module builds, "
                  f"longest shard {max(s['estimate_s'] for s in w) / 3600:.2f} h")
    built = sum(secs[x] for w in waves for ms, _ in w for x in ms)
    print(f"estimate {total / 3600:.2f} h (cuts at {[round(c) for c in cuts]} s); module builds "
          f"{built / 3600:.2f} runner-h, {(built - serial) / 3600:.2f} h of them repeated in other shards")
    if a.github_output:
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            for i, w in enumerate(plan["waves"]):
                f.write(f"wave{i + 1}={json.dumps(list(range(len(w))))}\n")
            f.write(f"planned={len(planned)}\nestimate={total / 3600:.1f}h\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
