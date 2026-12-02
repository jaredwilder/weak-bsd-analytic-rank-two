#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$D"; sha256sum -c FEARLESS_CAMPAIGN_SHA256SUMS
cd "$P"; test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
B="$D/fearless-campaign-build"; mkdir -p "$B"
export D B
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:$B:$D"
for f in FearlessMoment FearlessMomentClose Fearless990 FearlessSeparator FearlessTail FearlessEuler FearlessGlobal FearlessCertified; do
  lean --root="$D" -o "$B/$f.olean" "$D/$f.lean" 2>&1 | tee "$B/$f.log"
  if grep -Eq "sorryAx|error:" "$B/$f.log"; then exit 1; fi
done
set +e
lean "$D/FearlessCampaignWhole.lean" 2>&1 | tee "$B/FearlessCampaignWhole.log"
s=${PIPESTATUS[0]}
set -e
echo "Whole target exit: $s (expected failure; not a certificate)"
test "$s" -ne 0
'
cd "$D"
python3 FearlessMomentExperiment.py > "$B/FearlessMomentExperiment.jsonl"
python3 Fearless990b1.py > "$B/Fearless990b1.jsonl"
