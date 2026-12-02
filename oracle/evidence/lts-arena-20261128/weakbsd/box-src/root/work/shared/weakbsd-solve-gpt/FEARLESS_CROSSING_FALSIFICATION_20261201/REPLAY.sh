#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in ClaudeRank29 Explicit29 Negative29 CrossingCounterexample FrickeRigidity LowOrderLower UniqueFrickeControl; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  echo "COMPILED=$m"
  test -s "$m.olean"
done
grep -Fq "'FearlessCrossingCounterexample.reject_crossing_rank_law' depends on axioms: [propext, Classical.choice, Quot.sound]" CrossingCounterexample.replay.log
grep -Fq "'FearlessFrickeRigidity.scale_unique' depends on axioms: [propext, Classical.choice, Quot.sound]" FrickeRigidity.replay.log
if bash build.sh FullSurvivingStrike > FullSurvivingStrike.replay.log 2>&1; then
  grep -Fq 'FULL_TARGET_ACCEPT fearless_surviving_full' FullSurvivingStrike.replay.log
else
  grep -Fq 'AXIOM_REJECT fearless_surviving_full' FullSurvivingStrike.replay.log
  echo FULL_TARGET_OPEN
fi
