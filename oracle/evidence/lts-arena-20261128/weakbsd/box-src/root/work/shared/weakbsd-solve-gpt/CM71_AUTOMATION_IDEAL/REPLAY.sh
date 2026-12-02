#!/bin/bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/CM71_AUTOMATION_IDEAL
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$S/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --root="$D" -o "$D/CM71Ideal.olean" "$D/CM71Ideal.lean" > "$D/replay.log" 2>&1
! grep -Eq 'sorryAx|error:' "$D/replay.log"
grep 'depends on axioms' "$D/replay.log"
