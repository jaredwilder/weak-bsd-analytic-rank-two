#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_HASSE_DISK_20261201_2004
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE=$(cat "$D/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/FEARLESS_JENSEN_CLOSE_20261201:$BASE"
h=$(git -C "$P" rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
"$B" --root="$D" -o "$D/E2605Far4105.olean" "$D/E2605Far4105.lean" > "$D/E2605Far4105.replay.log" 2>&1 ||
  { echo "BUILD_ERROR";cat "$D/E2605Far4105.replay.log";exit 1; }
if grep -Eq 'sorryAx|error:' "$D/E2605Far4105.replay.log"; then
  echo "BAD_AXIOM_OR_COMPILER_ERROR";exit 2
fi
grep -Fq 'E2605_genuine_third_remote_moment_nonnegative_from_4105' "$D/E2605Far4105.replay.log"
echo "KERNEL_CLEAN_E2605_SHARP_REMOTE_TAIL_FROM_4105"
(cd "$D" && sha256sum E2605Far4105.lean REPLAY_E2605.sh > E2605_SHA256SUMS)
sha256sum "$S/GPT6_AUDIT_20261201_1320/Audited2605Scale.lean" "$S/GPT6_SHARP_HEAT_20261201_1727/E2605SharpFar.lean" > "$D/E2605_DEPENDENCIES_SHA256SUMS"
echo "DONE: actual FULL INFINITE E2605 heat positive all t>=4105, third log remote integral >=0, NO sorryAx, UNRESTRICTED BSD OPEN."
