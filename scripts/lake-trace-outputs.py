#!/usr/bin/env python3
"""The input-to-output mappings `lake build -o` would list, from the trace files of a build
directory, without packing every module's archive again.

usage: scripts/lake-trace-outputs.py [--new | --unpacked] BUILD_DIR STAGED

`lake build -o` lists, for each output of the root package it fetched, the output's input hash and
its cached artifacts: for a module its .ltar archive, which Lake 4.34 packs again for every module
it unpacked from a staged archive (the full gate's assemble job spent about 9 of its 10 minutes on
that, each shard 2.5-8.6 minutes after its build). The trace file Lake writes next to each output
(`*.trace` below BUILD_DIR, normally .lake/build) holds the same input hash (`depHash`) and, for a
module, its .olean/.ilean/.c instead of the archive. STAGED is what the job unstaged
(scripts/lake-unstage.py --list: the staging directories' schema line, then their `[input hash,
output]` lines, the one Lake's cache kept first).

Each trace with an input hash in STAGED gets that line. A module trace whose input hash STAGED
does not hold (a module built here) gets its archive's name from the `.ltar.hash` file Lake writes
when it packs the archive (`lake build <module>:ltar` packs that module alone; `-o` would pack
every module of the closure). Any other trace whose output is one artifact (an object file or an
executable built here, cached by Lake under that name) gets `[input hash, artifact]`.

Prints the mappings file (exit 0), or with --new only the outputs made here (a shard's stage:
later jobs restore the rest from where this job did). A module built here without an archive is
listed on stderr, exit status 3: pack it first, or use `lake build --no-build ... -o`. With
--unpacked, prints the names of those modules instead (for `lake build <module>:ltar`), exit 0.
No schema line in STAGED (nothing was unstaged): exit 3.

On the full build of run 47816555601 (8,065 outputs) this gives exactly the lines `lake build
--no-build <every target and executable> -o` gave.
"""
import argparse, json, os, pathlib, sys


def read_staged(path):
    """(schema line or None, {input hash: line}) of STAGED; the first line for a hash wins."""
    header, lines = None, {}
    p = pathlib.Path(path)
    for line in p.read_text().splitlines() if p.exists() else []:
        if not line.strip():
            continue
        entry = json.loads(line)
        if isinstance(entry, list):
            lines.setdefault(entry[0], line)
        elif header is None:
            header = line
    return header, lines


def scan(build_dir, staged):
    """({input hash: mappings line}, {input hash: line} of outputs made here, [module names made
    here without an archive])."""
    build = pathlib.Path(build_dir)
    lib = build / "lib" / "lean"
    out, new, unpacked = {}, {}, []
    for root, _, files in sorted(os.walk(build)):
        for f in sorted(files):
            if not f.endswith(".trace"):
                continue
            p = pathlib.Path(root) / f
            trace = json.loads(p.read_text())
            h, o = trace.get("depHash"), trace.get("outputs")
            if h is None or o is None or h in out:
                continue
            if h in staged:
                out[h] = staged[h]
                continue
            if isinstance(o, str):
                line = json.dumps([h, o], separators=(",", ":"))
            elif p.is_relative_to(lib):
                rel = p.relative_to(lib).with_suffix("")
                ltar = build / "ir" / rel.with_suffix(".ltar.hash")
                if not ltar.exists():
                    unpacked.append(".".join(rel.parts))
                    continue
                line = json.dumps([h, ltar.read_text().strip() + ".ltar"], separators=(",", ":"))
            else:
                unpacked.append(str(p))
                continue
            out[h] = new[h] = line
    return out, new, unpacked


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--new", action="store_true", help="only the outputs made here")
    mode.add_argument("--unpacked", action="store_true",
                      help="print the modules built here that have no archive")
    ap.add_argument("build_dir")
    ap.add_argument("staged")
    a = ap.parse_args()
    header, staged = read_staged(a.staged)
    out, new, unpacked = scan(a.build_dir, staged)
    if a.unpacked:
        sys.stdout.write("".join(m + "\n" for m in unpacked))
        return 0
    if header is None:
        print("no schema line in the staged mappings", file=sys.stderr)
        return 3
    for m in unpacked:
        print(f"no archive for {m} (built here)", file=sys.stderr)
    if unpacked:
        return 3
    sys.stdout.write("\n".join([header, *(new if a.new else out).values()]) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
