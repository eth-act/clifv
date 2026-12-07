#!/usr/bin/env bash
# Download artifact NAME of run RUN into DIR (as actions/download-artifact with `name` and `path`)
# over PARTS parallel byte ranges, and check the artifact's sha256 digest. One stream of the
# 6.3 GB lake-full took 60 s in one job and 11.4 min in another at the same time (run
# 47855074828, jobs audit and assemble); the blob store serves byte ranges.
#
# usage: .github/scripts/fetch-artifact.sh NAME RUN DIR
# env: GH_TOKEN, GITHUB_REPOSITORY, GITHUB_API_URL; FETCH_PARTS (default 16)
set -euo pipefail
name=$1 run=$2 dir=$3 parts=${FETCH_PARTS:-16}
read -r id size digest < <(gh api "repos/$GITHUB_REPOSITORY/actions/runs/$run/artifacts?name=$name&per_page=100" \
  --jq '[.artifacts[] | select(.expired | not)] | last | "\(.id // "") \(.size_in_bytes // "") \(.digest // "")"')
[[ -n $id && -n $size ]] || { echo "::error::run $run has no unexpired artifact $name"; exit 1; }
start=$(date +%s)
tmp=$(mktemp -d "${RUNNER_TEMP:-/tmp}/fetch.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
# a short-lived signed URL of the zip (the API answers with a redirect to it)
url=$(curl -fsS -o /dev/null -w '%{redirect_url}' -H "Authorization: Bearer $GH_TOKEN" \
  "${GITHUB_API_URL:-https://api.github.com}/repos/$GITHUB_REPOSITORY/actions/artifacts/$id/zip")
[[ -n $url ]] || { echo "::error::no download URL for artifact $id"; exit 1; }
chunk=$(( (size + parts - 1) / parts ))
pids=()
for (( i = 0; i * chunk < size; i++ )); do
  s=$(( i * chunk )) e=$(( (i + 1) * chunk - 1 ))
  (( e < size )) || e=$(( size - 1 ))
  curl -fsS --retry 5 --retry-all-errors -r "$s-$e" -o "$tmp/part.$(printf %04d "$i")" "$url" & pids+=($!)
done
for p in "${pids[@]}"; do wait "$p"; done
# one part at a time, so the disk holds the archive at most once more
for p in "$tmp"/part.*; do cat "$p" >> "$tmp/artifact.zip"; rm "$p"; done
got=$(stat -c %s "$tmp/artifact.zip")
(( got == size )) || { echo "::error::$name: downloaded $got of $size bytes"; exit 1; }
if [[ -n $digest ]]; then
  echo "${digest#sha256:}  $tmp/artifact.zip" | sha256sum --check --quiet \
    || { echo "::error::$name: sha256 differs from the artifact's digest $digest"; exit 1; }
fi
mkdir -p "$dir"
# a large zip64 archive trips unzip's overlap heuristic ("possible zip bomb")
UNZIP_DISABLE_ZIPBOMB_DETECTION=TRUE unzip -q -o "$tmp/artifact.zip" -d "$dir"
echo "$name of run $run: $(( size / 1048576 )) MiB in $(( $(date +%s) - start )) s ($parts ranges)"
