#!/usr/bin/env bash
# Stage just the up-to-date outputs in the stock executables' import cone, not
# the whole Full gate baseline on every runner. Plan from what Lake actually
# restored (including this workflow's own cache), not the baseline's source diff.
# Usage: bash .github/scripts/stock-comparison-plan.sh OUT STAGE
set -euo pipefail
out=$1 stage=$2
mkdir -p "$out"
mapfile -t exes < <(python3 scripts/stock-comparison-lean-build.py --print exes)
mapfile -t roots < <(python3 scripts/stock-comparison-lean-build.py --print roots)
(( ${#exes[@]} && ${#exes[@]} == ${#roots[@]} )) || { echo 'No stock executable roots'; exit 1; }

# Even on a cache miss Lake emits the available outputs. Ask for executables as
# well so a cached link can travel with the modules. Probe roots separately only
# after a miss: an executable or C object can be stale without any stale module.
if ! lake build --no-build "${exes[@]}" -o "$out/inputs.jsonl" > "$out/plan-restore.log" 2>&1; then
  if ! lake build --no-build "${roots[@]}" > "$out/plan-roots.log" 2>&1; then
    sed -n 's/^✖ \[[0-9]*\/[0-9]*\] Building \([^ ]*\).*/\1/p' "$out/plan-roots.log" |
      sort -u > "$out/plan-missing.txt"
    if [[ ! -s "$out/plan-missing.txt" ]]; then
      tail -n 30 "$out/plan-roots.log"
      echo '::error::Lake failed to list stale stock comparison modules'
      exit 1
    fi
  fi
fi
lake cache stage "$out/inputs.jsonl" "$stage"
echo "Stock inputs: $(du -sh "$stage" | cut -f1)"
if [[ -s "$out/plan-missing.txt" ]]; then
  # the newest runner timings of a Full gate run on main (its report's `lake-module-peaks`)
  # override the committed table's rows; without a token or an artifact, the committed table only
  profile=()
  if [[ -n ${GH_TOKEN:-} ]]; then
    peaks_run=$(gh api "repos/$GITHUB_REPOSITORY/actions/artifacts?name=lake-module-peaks&per_page=100" \
      --jq '[.artifacts[] | select(.expired | not)
             | select(.workflow_run.repository_id != null and .workflow_run.head_repository_id == .workflow_run.repository_id)
             | select(.workflow_run.head_branch == "main")]
            | sort_by(.created_at) | last | .workflow_run.id // ""' 2>/dev/null) || peaks_run=
    if [[ -n $peaks_run ]] && gh run download "$peaks_run" --repo "$GITHUB_REPOSITORY" -n lake-module-peaks \
        -D "$out/peaks-latest" 2>/dev/null && [[ -s "$out/peaks-latest/lake-module-peaks.tsv" ]]; then
      echo "runner timings: lake-module-peaks of run $peaks_run"
      profile=(--profile scripts/lake-module-peaks.tsv --profile "$out/peaks-latest/lake-module-peaks.tsv")
    fi
  fi
  python3 scripts/ci-build-plan.py --base HEAD --missing "$out/plan-missing.txt" "${profile[@]}" \
    --shards 4 --waves 3 --time-scale 2 --prefix-scale FV.Opt.Proof.=1.5 --ram 15G \
    --out "$out/ci-plan.json" "${roots[@]}"
  if [[ $(jq '.planned' "$out/ci-plan.json") == 0 ]]; then
    echo '::error::Lake reported stale modules outside the stock comparison plan'
    exit 1
  fi
  # Keep small incremental builds on the measuring runner. On the hosted image,
  # each build wave pays runner startup and stage transfers before it can build.
  jq -r '
    (.serial_s >= 3600 and ([.waves[] | length] | add) > 1) as $shard |
    .waves | to_entries[] | "wave\(.key + 1)=\(if $shard then [range(.value | length)] else [] end | tojson)"
  ' "$out/ci-plan.json" >> "$GITHUB_OUTPUT"
else
  printf 'wave1=[]\nwave2=[]\nwave3=[]\n' >> "$GITHUB_OUTPUT"
fi
