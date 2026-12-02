#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for m in TwistBlind SameParity HeightBase HeightGap RationalHeightBox ActualCanonicalGap DuplicationResultant DuplicationHeight PointDuplicationHeight EffectiveCanonicalHeight E2605HeightGap IntegrationAudit; do
  bash build.sh "$m" > "$m.replay.log" 2>&1
  test -s "$m.olean"
  if grep -Eq 'error:|sorryAx' "$m.replay.log"; then exit 2; fi
  echo "CLEAN=$m"
done
for m in HeightCloseStrike FullHeightStrike; do
  if bash build.sh "$m" > "$m.replay.log" 2>&1; then
    echo "STRIKE_RETURNED_SUCCESS=$m"
  else
    grep -Fq AXIOM_REJECT "$m.replay.log"
    echo "STRIKE_OPEN=$m"
  fi
done
