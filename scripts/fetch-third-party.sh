#!/usr/bin/env bash
# Fetch pinned external sources into third_party/. See docs/PINS.md.
# usage: scripts/fetch-third-party.sh [wasmtime] [lnsym]     (default: both)
set -euo pipefail
cd "$(dirname "$0")/.."
want=" ${*:-wasmtime lnsym} "
# run "$@" (a fetch into DIR, the first argument) up to 4 times: github.com answers clones with
# transient errors (HTTP 403 in Full gate runs 47810317597 and 48014728290); a failed attempt
# leaves no partial checkout behind
retry() {
  local dir=$1 k; shift
  for k in 1 2 3 4; do
    "$@" && return 0
    rm -rf "$dir"
    (( k < 4 )) && { echo "fetch of $dir failed (attempt $k); retrying" >&2; sleep $(( k * 15 )); }
  done
  return 1
}
fetch_wasmtime() {
  git clone -q --depth 1 --branch "$WASMTIME_TAG" --filter=blob:none --sparse \
    https://github.com/bytecodealliance/wasmtime third_party/wasmtime &&
    git -C third_party/wasmtime sparse-checkout set cranelift
}
fetch_lnsym() {
  git clone -q https://github.com/leanprover/LNSym third_party/lnsym-upstream &&
    git -C third_party/lnsym-upstream checkout -q "$LNSYM_COMMIT"
}
if [[ $want == *" wasmtime "* ]]; then
  WASMTIME_TAG=v49.0.1
  WASMTIME_COMMIT=46c23a87dac1465986a8ad53ba6a7ae49372857b
  [ -d third_party/wasmtime ] || retry third_party/wasmtime fetch_wasmtime
  test "$(git -C third_party/wasmtime rev-parse HEAD)" = "$WASMTIME_COMMIT"
fi
if [[ $want == *" lnsym "* ]]; then
  LNSYM_COMMIT=5c05220ff970e3bdd7813ad0c9ef3741522c8b92
  [ -d third_party/lnsym-upstream ] || retry third_party/lnsym-upstream fetch_lnsym
  test "$(git -C third_party/lnsym-upstream rev-parse HEAD)" = "$LNSYM_COMMIT"
fi
