#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in JensenDisk JensenCount JensenRank TreeHarness TreeBatch ExpandedBatch PoisonCheck; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  if grep -q 'error:' "$m.replay.log"; then exit 2; fi
  echo "COMPILED=$m"
done
test "$(grep -c 'BATCH_KERNEL_CLEAN tree_control_' TreeBatch.replay.log)" -eq 5
grep -Fq 'NEGATIVE_CONTROL_PASS success=false rejected=1' PoisonCheck.replay.log
if bash build.sh FullJensenStrike > FullJensenStrike.replay.log 2>&1; then
  grep -Fq 'FULL_TARGET_ACCEPT fearless_jensen_full' FullJensenStrike.replay.log
else
  grep -Fq 'AXIOM_REJECT fearless_jensen_full' FullJensenStrike.replay.log
  echo FULL_TARGET_OPEN
fi
