#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in CoreSearch FastNames FastSearch FastControl FastBatch; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  echo "BUILD_CLEAN=$m"
done
grep -Fq 'AXIOM_PASS fast_index_control' FastControl.replay.log
grep -Fq 'AXIOM_PASS fast_mw_control' FastControl.replay.log
grep -Fq 'PROBE_KERNEL_CLEAN harvest_mw' FastBatch.replay.log
grep -Fq 'PROBE_KERNEL_CLEAN harvest_index' FastBatch.replay.log
for pair in 'RejectTarget:AXIOM_REJECT' 'RejectWrongType:TARGET_MISMATCH' 'RejectPoison:AXIOM_REJECT'; do
  m=${pair%%:*}; marker=${pair#*:}
  if bash build.sh "$m" > "$m.replay.log" 2>&1; then
    echo "NEGATIVE_CONTROL_FAILED=$m"; exit 2
  fi
  grep -Fq "$marker" "$m.replay.log"
  echo "NEGATIVE_CONTROL_PASSED=$m"
done
grep -Fq 'reject_poison_search success=false' RejectPoison.replay.log
if bash build.sh FullFast > FullFast.replay.log 2>&1; then
  grep -Fq 'FULL_TARGET_ACCEPT fearless_harness_full' FullFast.replay.log
  echo 'FULL_TARGET=CLEAN'
else
  echo 'FULL_TARGET=OPEN_OR_BUILD_ERROR'
  tail -8 FullFast.replay.log
fi
echo 'HARNESS_CONTROLS=PASS'
