#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in SquareUniformization ActualPointMap FourierPrimitive CMTraceMap FrickePrimitive E2605GeometricRelease GeometricBatch; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  test -s "$m.olean"
  if grep -Eq 'error:|sorryAx' "$m.replay.log"; then exit 2; fi
  echo "CLEAN=$m"
done
test "$(grep -c 'BATCH_KERNEL_CLEAN geo_control_' GeometricBatch.replay.log)" -eq 3
for m in GeometricHeightStrike FullGeometricStrike; do
  if bash build.sh "$m" > "$m.replay.log" 2>&1; then
    echo "STRIKE_RETURNED_SUCCESS=$m"
  else
    grep -Fq AXIOM_REJECT "$m.replay.log"
    echo "STRIKE_OPEN=$m"
  fi
done
