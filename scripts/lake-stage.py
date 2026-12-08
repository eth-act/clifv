#!/usr/bin/env python3
"""`lake cache stage` without a Lake cache: stage the outputs a mappings file names, taking the
artifacts from earlier staging directories.

usage: scripts/lake-stage.py MAPPINGS OUT [--from DIR]... [--skip FILE]

MAPPINGS is an input-to-output mappings file (`lake build -o`: a schema-version line, then one
`[input hash, output]` JSON array per line). As `lake cache stage MAPPINGS OUT` does, OUT receives
a copy of it as outputs.jsonl and every artifact its outputs name (Lake's
CacheMap.collectOutputDescrs over the mappings, a later line for an input hash replacing an
earlier one: a string is an artifact file name, a number a content hash without extension, arrays
and objects are searched), here hard-linked (else copied) from the first file of that name below
the --from directories instead of from the Lake cache. Artifact names are content hashes, so any
file of that name holds the same bytes. An artifact found nowhere is an error (as in `lake cache
stage`) unless an entry of FILE (--skip: mappings lines, other lines ignored) names it: those are
left out.

The full gate (.github/workflows/full-gate.yml) publishes `lake-full` with this: job assemble
decides with Lake that the build is complete and uploads the build's mappings and, staged with
--skip (what it unstaged from the downloaded staging directories, scripts/lake-unstage.py
--list), the artifacts it made itself; job publish stages the mappings from the baseline
`lake-full`, the waves' stages and those, beside the report. `lake cache unstage OUT` then
restores what it would after `lake cache stage`.
"""
import argparse, json, os, pathlib, shutil, sys


def descrs(out):
    """Artifact file names an output names (Lake's CacheMap.collectOutputDescrs)."""
    if out is None or isinstance(out, bool):
        return []
    if isinstance(out, int):
        if not 0 <= out < 2 ** 64:
            raise ValueError(f"unsupported output: {out}")
        return [f"{out:016x}"]
    if isinstance(out, str):
        return [out]
    if isinstance(out, list):
        return [d for o in out for d in descrs(o)]
    if isinstance(out, dict):
        return [d for o in out.values() for d in descrs(o)]
    raise ValueError(f"unsupported output: {out!r}")


def artifact_names(mappings):
    """Sorted artifact file names the mappings file's outputs name."""
    lines = pathlib.Path(mappings).read_text().splitlines()
    if not lines:
        raise ValueError(f"{mappings}: expected a schema version on line 1")
    outputs = {}
    for n, line in enumerate(lines[1:], 2):
        if not line.strip():
            continue
        entry = json.loads(line)
        if not isinstance(entry, list) or len(entry) < 2:
            raise ValueError(f"{mappings}:{n}: expected [input hash, output]")
        outputs[entry[0]] = entry[1]
    return sorted({d for o in outputs.values() for d in descrs(o)})


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("mappings")
    ap.add_argument("out")
    ap.add_argument("--from", dest="dirs", action="append", default=[], metavar="DIR")
    ap.add_argument("--skip", metavar="FILE", help="leave out the artifacts the mappings lines of FILE name")
    a = ap.parse_args()
    try:
        names = artifact_names(a.mappings)
    except ValueError as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
    skip = set()
    for line in pathlib.Path(a.skip).read_text().splitlines() if a.skip else []:
        entry = json.loads(line) if line.strip() else None
        if isinstance(entry, list) and len(entry) >= 2:
            skip.update(descrs(entry[1]))
    found = {}
    for d in a.dirs:
        for root, _, files in sorted(os.walk(d)):
            for f in sorted(files):
                found.setdefault(f, pathlib.Path(root) / f)
    out = pathlib.Path(a.out)
    out.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(a.mappings, out / "outputs.jsonl")
    missing, size, staged = [], 0, 0
    for n in names:
        if n in skip:
            continue
        src, dst = found.get(n), out / n
        if src is None:
            missing.append(n)
            continue
        if not dst.exists():
            try:
                os.link(src, dst)
            except OSError:
                shutil.copy2(src, dst)
        size += dst.stat().st_size
        staged += 1
    for n in missing:
        print(f"error: artifact not found below {' '.join(a.dirs) or '(no --from)'}: {n}", file=sys.stderr)
    print(f"{len(names)} artifacts: {staged} staged ({size / 2 ** 30:.1f} GiB), "
          f"{len(names) - staged - len(missing)} skipped, {len(missing)} missing")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main())
