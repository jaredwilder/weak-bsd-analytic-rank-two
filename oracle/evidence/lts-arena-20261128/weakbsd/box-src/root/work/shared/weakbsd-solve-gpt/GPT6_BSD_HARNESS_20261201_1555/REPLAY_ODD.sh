#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555
source "$D/ENV.sh"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
for mod in OddOnlyCM OddBench24989; do
  echo "BEGIN $mod"
  lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.replay.log" 2>&1 || { echo "FAIL $mod"; tail -65 "$D/$mod.replay.log"; exit 1; }
  python3 "$D/check_axioms.py" "$D/$mod.lean" "$D/$mod.replay.log" || exit 1
  echo "CLEAN $mod"
done
echo ODD_SPEEDUP_REPLAY_2_OF_2
echo AUDIT_PASS_NOT_FULL_BSD
