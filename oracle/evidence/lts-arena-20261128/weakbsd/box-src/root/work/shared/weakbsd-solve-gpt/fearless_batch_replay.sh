#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$D"; sha256sum -c FEARLESS_BATCH_SHA256SUMS
cd "$P"; test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
B="$D/fearless-replay-build"; mkdir -p "$B"
export D B
lake env bash -c '
set -euo pipefail
export LEAN_PATH="$B:$LEAN_PATH"
for f in GPTConsolidated05 GPTMordellWeilAudit FearlessLimit FearlessDet FearlessSparse FearlessScale FearlessDual FearlessDistortion FearlessSparseBand FearlessMeromorphic FearlessFinal FearlessTransfer; do
  lean --root="$D" -o "$B/$f.olean" "$D/$f.lean" 2>&1 | tee "$B/$f.log"
  if grep -Eq "sorryAx|error:" "$B/$f.log"; then exit 1; fi
done
set +e
lean "$D/FearlessWholeBatch.lean" 2>&1 | tee "$B/FearlessWholeBatch.log"
status=${PIPESTATUS[0]}
set -e
echo "Whole target exit: $status (expected failure; not a certificate)"
test "$status" -ne 0
'
python3 "$D/FearlessScaleExperiment.py" > "$B/FearlessScaleExperiment.jsonl"
