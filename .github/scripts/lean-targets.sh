#!/usr/bin/env bash
# The Lean targets of the full gate, one per line (.github/workflows/full-gate.yml, scripts/main-gate.sh).
#   all:  every library (FV FVTest Corpus): the nightly and weekly runs
#   gate: FVTest, Corpus and the modules some gate line consumes (scripts/gate-roots.py): every
#         push. A module outside their import closure is evidence: only the nightly/weekly run
#         builds it (docs/TO-PROVE.md, "The full gate list").
# usage: .github/scripts/lean-targets.sh all|gate     (cwd: the repository root)
set -euo pipefail
case "${1:-}" in
  all) printf '%s\n' FV FVTest Corpus ;;
  gate)
    roots=$(python3 scripts/gate-roots.py)
    [[ -n $roots ]] || { echo "lean-targets: scripts/gate-roots.py printed no module" >&2; exit 1; }
    printf '%s\n' FVTest Corpus "$roots"
    ;;
  *) echo "usage: $0 all|gate" >&2; exit 2 ;;
esac
