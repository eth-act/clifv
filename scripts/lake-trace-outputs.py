#!/usr/bin/env python3
"""The input-to-output mappings `lake build -o` would list, from the trace files of a build
directory, without packing every module's archive again.

usage: scripts/lake-trace-outputs.py BUILD_DIR STAGED > MAPPINGS

`lake build -o` lists, for each output of the root package it fetched, the output's input hash and
its cached artifacts: for a module its .ltar archive, which Lake 4.34 packs again for every module
it unpacked from a staged archive (most of the full gate's assemble job: about 9 of its 10
minutes). The trace file Lake writes next to each output (`*.trace` below BUILD_DIR, normally
.lake/build) holds the same input hash (`depHash`) and, for a module, its .olean/.ilean/.c instead
of the archive. STAGED is what the job unstaged (scripts/lake-unstage.py --list: the staging
directories' schema line, then their `[input hash, output]` lines, the one Lake's cache kept
first). Each trace with an input hash in STAGED gets that line; any other trace whose output is
one artifact (an object file or an executable built here, cached by Lake under that name) gets
`[input hash, artifact]`. A module trace whose input hash STAGED does not hold (a module built
here) has no archive: those are listed on stderr and the exit status is 3; then use
`lake build --no-build ... -o` instead.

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


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("build_dir")
    ap.add_argument("staged")
    a = ap.parse_args()
    header, staged = read_staged(a.staged)
    out, built = {}, []
    for root, _, files in sorted(os.walk(a.build_dir)):
        for f in sorted(files):
            if not f.endswith(".trace"):
                continue
            p = pathlib.Path(root) / f
            trace = json.loads(p.read_text())
            h, o = trace.get("depHash"), trace.get("outputs")
            if h is None or h in out:
                continue
            if h in staged:
                out[h] = staged[h]
            elif isinstance(o, str):
                out[h] = json.dumps([h, o], separators=(",", ":"))
            elif o is not None:
                built.append(str(p))
    if header is None:
        print("no schema line in the staged mappings", file=sys.stderr)
        return 3
    for p in built:
        print(f"no staged archive for {p}", file=sys.stderr)
    if built:
        return 3
    sys.stdout.write("\n".join([header, *out.values()]) + "\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
