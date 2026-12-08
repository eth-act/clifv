#!/usr/bin/env bash
# One shard of the full-gate build (.github/workflows/full-gate.yml): build the modules
# scripts/ci-build-plan.py assigned to shard SHARD of wave WAVE, with the memory-aware scheduler,
# then stage their Lake cache outputs in OUT/stage for the later waves. When some modules fail,
# the ones that built are staged anyway (later waves and the assemble job reuse them) and the
# script exits non-zero.
#
# usage: .github/scripts/full-gate-shard.sh PLAN.json WAVE SHARD OUT
# Expects the Lake cache variables (LAKE_ARTIFACT_CACHE, LAKE_RESTORE_ARTIFACTS, LAKE_CACHE_DIR)
# and FV_MEMCAP_OFF=1 (no cgroup scopes on runners; swap stays usable); the imports from earlier
# waves and the baseline build must already be unstaged into LAKE_CACHE_DIR. FV_UNSTAGED_LIST
# (fv-lean's `unstaged-list`: what was unstaged) lets the stage hold only the outputs built here,
# each archive packed alone; without it, or when a trace does not resolve, the stage holds the
# whole closure, whose restored archives `lake build -o` packs again (2.5-8.6 min per shard in
# run 47800061499).
set -euo pipefail
plan=$1 wave=$2 shard=$3 out=$4
mkdir -p "$out"
python3 - "$plan" "$wave" "$shard" > "$out/modules.txt" <<'EOF'
import json, sys
plan = json.load(open(sys.argv[1]))
print("\n".join(plan["waves"][int(sys.argv[2]) - 1][int(sys.argv[3])]["modules"]))
EOF
mapfile -t mods < "$out/modules.txt"
echo "wave $wave shard $shard: ${#mods[@]} modules"
# Default limits for a 16 GB GitHub-hosted runner with swap: light modules packed within 15G of
# recorded peaks (at most 3 lean processes on 4 vCPUs), modules above 12G alone; caps only steer
# the packing. A larger runner sets FV_CI_BUDGET / FV_CI_HEAVY / FV_CI_MAX_JOBS (repository
# variables FULL_GATE_BUDGET / FULL_GATE_HEAVY / FULL_GATE_MAX_JOBS, docs/TO-PROVE.md §7);
# FV_CI_MEM_MODEL (FULL_GATE_MEM_MODEL) `anon` caps modules by their recorded anonymous memory.
rc=0
# FV_SHARD_REUSE=1 (full-gate.yml, FULL_GATE_SHARD_REUSE): a module several shards of this wave
# need is built once, by the first of them to start it, and sent to the others (.github/scripts/shard-reuse.py)
peer_args=() reuse_pid=
if [[ ${FV_SHARD_REUSE:-} == 1 && -n ${ACTIONS_RUNTIME_TOKEN:-} && -n ${FV_UNSTAGED_LIST:-} ]] \
    && python3 .github/scripts/shard-reuse.py plan "$plan" "$wave" "$shard" "$out/peer"; then
  mkdir -p "$out/sched"
  # `off` once the agent exits for any reason (also SIGKILL), so the scheduler stops waiting for it
  { python3 .github/scripts/shard-reuse.py run "$out/peer" --wave "$wave" --shard "$shard" \
      --list "$FV_UNSTAGED_LIST" > "$out/sched/reuse.log" 2>&1 || true; touch "$out/peer/off"; } &
  reuse_pid=$!
  peer_args=(--peer-dir "$out/peer")
fi
python3 scripts/lake-serial-build.py --only "$out/modules.txt" --out "$out/sched" \
  --record "$out/peaks.tsv" --budget "${FV_CI_BUDGET:-15G}" --heavy "${FV_CI_HEAVY:-12G}" \
  --heavy-avail 0 --pause-avail 1G --max-jobs "${FV_CI_MAX_JOBS:-3}" --margin 1.0 --max-cap 48G \
  --mem-model "${FV_CI_MEM_MODEL:-rss}" \
  --retry-failed --drift-time-scale 0 "${peer_args[@]}" \
  "${mods[@]}" || rc=$?
if [[ -n $reuse_pid ]]; then
  # the agent sends what is left to send, then exits
  touch "$out/peer/stop"
  wait "$reuse_pid" || true
  grep -E 'reuse: (sent [0-9]+ modules in|failed)' "$out/sched/reuse.log" || true
fi
# with failed modules, `lake build --no-build` exits non-zero but still restores and checks every
# module that is up to date
if ! lake build --no-build "${mods[@]}" > "$out/no-build.log" 2>&1; then
  (( rc )) || { tail -n 40 "$out/no-build.log"; exit 1; }
fi
list=${FV_UNSTAGED_LIST:-}
staged_new=0
if [[ -s $list ]]; then
  # the modules built here (what the trace files show and nothing unstaged holds), each packed
  # alone; later jobs restore everything else from the baseline and the stages this job had
  mapfile -t built < <(python3 scripts/lake-trace-outputs.py --unpacked .lake/build "$list")
  facets=()
  for m in "${built[@]}"; do facets+=("+$m:ltar"); done
  if (( ${#facets[@]} == 0 )) || lake build "${facets[@]}" > "$out/pack.log" 2>&1; then
    if python3 scripts/lake-trace-outputs.py --new .lake/build "$list" > "$out/outputs.jsonl"; then
      staged_new=1
    fi
  else
    tail -n 20 "$out/pack.log"
  fi
fi
if (( ! staged_new )); then
  echo "staging the closure (lake build -o)"
  lake build --no-build "${mods[@]}" -o "$out/outputs.jsonl" >> "$out/no-build.log" 2>&1 || true
fi
lake cache stage "$out/outputs.jsonl" "$out/stage"
echo "staged $(( $(wc -l < "$out/outputs.jsonl") - 1 )) outputs ($( (( staged_new )) && echo 'built here' || echo 'closure'))"
du -sh "$out/stage"
exit "$rc"
