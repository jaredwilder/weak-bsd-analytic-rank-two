#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in SpectralSupport SpectralEnergy SpectralGram PeerIntegration; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  test -s "$m.olean"
  if grep -Eq 'error:|sorryAx' "$m.replay.log"; then exit 2; fi
  echo "CLEAN=$m"
done
for m in SymRoots PolynomialEuler RankinAnalytic ResidueTree; do
  bash residue-build.sh "$m" > "$m.replay.log" 2>&1
  test -s "$m.olean"
  if grep -Eq 'error:|sorryAx' "$m.replay.log"; then exit 2; fi
  echo "CLEAN=$m"
done
for m in FullSpectralStrike ExactEulerStrike FullRankinStrike ResidueFocused; do
  if [[ "$m" == FullSpectralStrike || "$m" == ExactEulerStrike ]]; then B=build.sh; else B=residue-build.sh; fi
  if bash "$B" "$m" > "$m.replay.log" 2>&1; then
    echo "STRIKE_RETURNED_SUCCESS=$m"
  else
    grep -Fq AXIOM_REJECT "$m.replay.log"
    echo "STRIKE_OPEN=$m"
  fi
done
