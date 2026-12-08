#!/usr/bin/env bash
# Wait until the COUNT shard jobs of wave WAVE of this full-gate run have finished, and print the
# wave's result as a job's `needs.<job>.result` would read: `success` if every shard succeeded,
# `skipped` if the wave has no shard, else `failure`. Job assemble (.github/workflows/full-gate.yml)
# needs only the waves before the last one (scripts/ci-build-plan.py --align-last puts the last
# planned wave in wave 4), so it restores the earlier outputs while the last wave builds.
#
# usage: .github/scripts/wait-wave.sh WAVE COUNT
# env: GH_TOKEN, GITHUB_REPOSITORY, GITHUB_RUN_ID; WAIT_POLL_S (default 20)
set -euo pipefail
wave=$1 count=$2
if (( count == 0 )); then echo skipped; exit 0; fi
start=$(date +%s) seen=0
while :; do
  # the latest attempt of each job; a matrix shard of wave W is named "Build wave W (i) / shard i"
  if states=$(gh api --paginate "repos/$GITHUB_REPOSITORY/actions/runs/$GITHUB_RUN_ID/jobs?filter=latest&per_page=100" \
      --jq ".jobs[] | select(.name | startswith(\"Build wave $wave \")) | \"\(.status) \(.conclusion)\""); then
    seen=$(grep -c . <<< "$states" || true)
    finished=$(grep -c '^completed ' <<< "$states" || true)
    if (( seen >= count && finished == seen )); then
      echo "wave $wave: $seen shards finished after $(( $(date +%s) - start )) s" >&2
      if grep -qv '^completed success$' <<< "$states"; then echo failure; else echo success; fi
      exit 0
    fi
  else
    echo "listing the run's jobs failed; polling again" >&2
  fi
  # the shard jobs start with this job (both need waves 1-3); none after 15 minutes means they
  # never will
  if (( seen == 0 && $(date +%s) - start > 900 )); then
    echo "wave $wave: no shard job after 15 minutes" >&2
    echo failure
    exit 0
  fi
  sleep "${WAIT_POLL_S:-20}"
done
