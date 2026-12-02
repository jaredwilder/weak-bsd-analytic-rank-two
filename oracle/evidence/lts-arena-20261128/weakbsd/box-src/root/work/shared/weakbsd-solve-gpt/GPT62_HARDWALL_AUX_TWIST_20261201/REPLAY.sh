#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT62_HARDWALL_AUX_TWIST_20261201
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_E32_PERIOD_BRIDGE_20261201_2103:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_MOMENT1_20261201_1745:$LEAN_PATH:$BASE:$S/GPT6_MIRACLE_CAMPAIGN_1830"
cd "$BSD_REPO"
h=$(git rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
(cd "$D"; sha256sum -c SHA256SUMS)
for m in OddSquarefreeCoeff OddSquarefreeAnalytic Gauss31 Gauss80755 CRTNegative Twist80755Fricke Twist80755Kernel Twist80755Actual Twist80755Order Twist80755CentralSeries; do
 lake env lean --root="$D" -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.replay.log" 2>&1 || { cat "$D/$m.replay.log"; exit 3; }
 if grep -Eq 'sorryAx|error:' "$D/$m.replay.log"; then cat "$D/$m.replay.log"; exit 4; fi
 grep 'depends on axioms:' "$D/$m.replay.log"
 echo "KERNEL_CLEAN=$m"
done
python3 "$D/central_exact.py" > "$D/central_exact.replay.log"
diff -u "$D/central_exact.log" "$D/central_exact.replay.log"
echo "EXACT_RATIONAL_ARITHMETIC_REPLAY=PASS (not Lean-certified evaluation)"
for m in FullTargetAttempt Rank3CloseAttempt; do
 set +e
 lake env lean --root="$D" "$D/$m.lean" > "$D/$m.replay.log" 2>&1
 rc=$?
 set -e
 test "$rc" -ne 0 || { echo "UNEXPECTED_SUCCESS_REQUIRES_AUDIT=$m"; exit 5; }
 grep -Eq 'unsolved goals|Tactic .* failed' "$D/$m.replay.log"
 echo "UNCLOSED=$m exit=$rc"
done
echo "RELEASE: 10 kernel-clean modules; exact rational central value enclosure; no claim of unconditional BSD."
