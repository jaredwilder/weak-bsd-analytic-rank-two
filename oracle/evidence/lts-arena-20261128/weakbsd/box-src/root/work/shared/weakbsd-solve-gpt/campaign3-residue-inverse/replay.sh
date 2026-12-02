#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for m in InverseEuler InverseConvergence FullHalfplane CoprimeSum PrimeSupport PrimeFormula HasseLog Roots HigherTail PrimeDecomp CentralPrime WholePrime AnalyticTail PrimeGerm; do
  ./build.sh "$m" > "$m.replay.log" 2>&1
  if grep -Eq 'error:|sorryAx' "$m.replay.log"; then cat "$m.replay.log"; exit 1; fi
  echo "CLEAN $m"
done
