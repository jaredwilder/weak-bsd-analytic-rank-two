#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$D"; sha256sum -c FEARLESS_ROUND3_SHA256SUMS
cd "$P"; test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
B="$D/fearless-round3-replay"; mkdir -p "$B/width/FormalConjectures/Wikipedia"
export D B
# Import only the definition from the pinned file; its admitted theorem is never used.
lake env lean -o "$B/width/FormalConjectures/Wikipedia/ModularityConjecture.olean" FormalConjectures/Wikipedia/ModularityConjecture.lean > "$B/ModularitySource.log" 2>&1
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$B/width:$LEAN_PATH"
lean --root="$D" -o "$B/width/FearlessWidth.olean" "$D/FearlessWidth.lean" 2>&1 | tee "$B/FearlessWidth.log"
! grep -Eq "sorryAx|error:" "$B/FearlessWidth.log"
'
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$LEAN_PATH:$B:$D/fearless-campaign-build:$D/GPT6_CAMPAIGN_20261130:$D"
for f in FearlessRecurrence FearlessGlobalRecurrence FearlessCorrectedModularity FearlessDeflation FearlessPrimitive FearlessRecurrenceControls; do
 lean --root="$D" -o "$B/$f.olean" "$D/$f.lean" 2>&1 | tee "$B/$f.log"
 ! grep -Eq "sorryAx|error:" "$B/$f.log"
done
set +e
lean "$D/FearlessRound3Whole.lean" 2>&1 | tee "$B/FearlessRound3Whole.log"
s=${PIPESTATUS[0]}
set -e
echo "Whole target exit: $s (expected failure; not a certificate)"
test "$s" -ne 0
'
cd "$D"
python3 Fearless9647Exact.py > "$B/Fearless9647Exact.log"
cmp Fearless9647Exact.log "$B/Fearless9647Exact.log"
python3 FearlessDeflationHoldout.py > "$B/FearlessDeflationHoldout.jsonl" 2> "$B/FearlessDeflationHoldout.log"
cmp FearlessDeflationHoldout.jsonl "$B/FearlessDeflationHoldout.jsonl"
echo NUMERIC_REPLAY_BYTE_IDENTICAL
