#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
source "$D/ENV.sh"
export S D
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
[[ "$(git -C "$P" rev-parse HEAD)" == 9097e2f90e66d2f6244209cb1c07f7120d17ec53 ]]
(cd "$D"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS")
while read -r m; do
  echo "START $m"
  lake env bash -c 'export LEAN_PATH="$D:$LEAN_PATH"; lean --root="$D" -o "$D/$1.olean" "$D/$1.lean"' _ "$m" > "$D/$m.replay.log" 2>&1
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|error\(|PANIC' "$D/$m.replay.log"; then cat "$D/$m.replay.log"; exit 1; fi
  cnt=$(grep -c 'depends on axioms:' "$D/$m.replay.log")
  if [[ "$cnt" -ne 1 ]]; then echo "MISSING/Ambiguous axiom audit: $m (count=$cnt)"; exit 1; fi
  if grep 'depends on axioms:' "$D/$m.replay.log" | sed -E 's/.*depends on axioms: \[//;s/\]//;s/propext|Classical.choice|Quot.sound|,| //g' | grep -q '[^[:space:]]'; then echo "UNEXPECTED axioms $m"; exit 1; fi
  echo "PASS $m"
done < "$D/MODULES.txt"
echo "E2605_ACTUAL_CANONICAL_RATIONAL_FROBENIUS_ALL_LIFTS_KUMMER_NONZERO_ZERO__7_MODULES_7_ENDPOINTS_KERNEL_PASS__BSD_OPEN"
