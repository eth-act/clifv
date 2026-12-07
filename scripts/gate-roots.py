#!/usr/bin/env python3
"""The Lean modules some gate line consumes: the targets the per-push Full gate builds.

usage: scripts/gate-roots.py [--closure] [--exes NAME...] [--root DIR]

Prints one module per line, sorted and unique: the roots, or with --closure the roots and every
local module they import (transitively). The roots are the union of
  * the `root` of every [[lean_exe]] in lakefile.toml;
  * every local module imported by scripts/**/*.lean, crate-proofs/**/*.lean and
    float-spec/**/*.lean (the audit files, the crate proofs, the float spec);
  * the modules named in `checkRoots` of crate-proofs/lakefile.lean (the fvcheck library);
  * the modules of READERS in scripts/elab-inputs.py (the gate line `elab-inputs.py check`);
  * every module of the FVTest and Corpus libraries.
A module outside the closure is evidence: only the nightly and weekly runs build it.

With --exes, the roots are only the `root`s of the named [[lean_exe]]s instead (the full gate's
job `exes` builds the closure of the gate executables' roots by itself).
"""
import argparse, importlib.util, pathlib, re, sys, tomllib

HERE = pathlib.Path(__file__).resolve().parent
IMPORT = re.compile(r"^(?:public\s+|meta\s+|private\s+)*import\s+(\S+)", re.M)
CHECK_ROOTS = re.compile(r"def\s+checkRoots\b[^#]*#\[(.*?)\]", re.S)


def load(name, file):
    spec = importlib.util.spec_from_file_location(name, HERE / file)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def roots(root, mods):
    out = set()
    cfg = tomllib.loads((root / "lakefile.toml").read_text())
    out |= {e["root"] for e in cfg.get("lean_exe", []) if "root" in e}
    for d in ("scripts", "crate-proofs", "float-spec"):
        for p in (root / d).rglob("*.lean"):
            if ".lake" not in p.parts:
                out |= {m for m in IMPORT.findall(p.read_text(errors="replace")) if m in mods}
    lf = root / "crate-proofs/lakefile.lean"
    if lf.exists():
        for body in CHECK_ROOTS.findall(lf.read_text()):
            out |= set(re.findall(r"`([A-Za-z0-9_.]+)", body))
    out |= set(load("elab_inputs", "elab-inputs.py").READERS)
    out |= {m for m in mods for lib in ("FVTest", "Corpus") if m == lib or m.startswith(lib + ".")}
    return out


def exe_roots(root, names):
    """The `root` modules of the [[lean_exe]]s `names`; exits on a name lakefile.toml lacks."""
    cfg = {e["name"]: e for e in tomllib.loads((root / "lakefile.toml").read_text()).get("lean_exe", [])}
    unknown = [n for n in names if n not in cfg or "root" not in cfg[n]]
    if unknown:
        sys.exit(f"no [[lean_exe]] with a root in lakefile.toml: {' '.join(unknown)}")
    return {cfg[n]["root"] for n in names}


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--closure", action="store_true", help="also every module the roots import")
    ap.add_argument("--exes", nargs="+", metavar="NAME",
                    help="roots: only these executables' root modules")
    ap.add_argument("--root", default=str(HERE.parent))
    a = ap.parse_args()
    root = pathlib.Path(a.root).resolve()
    _, mods, imports = load("lake_serial_build", "lake-serial-build.py").load_modules(root)
    rs = exe_roots(root, a.exes) if a.exes else roots(root, mods)
    unknown = sorted(rs - set(mods))
    if unknown:
        sys.exit(f"gate roots without a module source: {' '.join(unknown)}")
    out = set(rs)
    if a.closure:
        stack = list(rs)
        out = set()
        while stack:
            m = stack.pop()
            if m not in out:
                out.add(m)
                stack.extend(imports[m])
    sys.stdout.write("".join(m + "\n" for m in sorted(out)))
    return 0


if __name__ == "__main__":
    sys.exit(main())
