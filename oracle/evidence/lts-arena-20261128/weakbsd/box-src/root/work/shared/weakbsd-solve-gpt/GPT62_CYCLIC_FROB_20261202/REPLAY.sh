#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
source "$D/ENV.sh"
export S D
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$D"; sha256sum -c SHA256SUMS)
while read -r m; do
  lake env bash -c 'export LEAN_PATH="$D:$LEAN_PATH"; lean --root="$D" -o "$D/$1.olean" "$D/$1.lean"' _ "$m" > "$D/$m.replay.log" 2>&1
  if grep -Eq 'sorryAx|declaration uses .sorry.|error:|error\(|PANIC' "$D/$m.replay.log"; then cat "$D/$m.replay.log"; exit 1; fi
  grep 'depends on axioms:' "$D/$m.replay.log"
  if grep 'depends on axioms:' "$D/$m.replay.log" | sed -E 's/.*depends on axioms: \[//;s/\]//;s/propext|Classical.choice|Quot.sound|,| //g' | grep -q '[^[:space:]]'; then echo "Unexpected axioms"; exit 1; fi
  echo "PASS $m"
done < "$D/MODULES.txt"
echo "REPLAY_PASS 21 modules; BSD_OPEN"
