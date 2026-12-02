#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_E32_PERIOD_BRIDGE_20261201_2103
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_MOMENT1_20261201_1745:$BASE:$LEAN_PATH"
cd "$BSD_REPO"
h=$(git rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
lake env lean --version
if test -s "$D/SHA256SUMS"; then
 (cd "$D"; sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log" 2>&1 ||
   { cat "$D/SHA256_CHECK.log"; exit 2; }
fi
if test -s "$D/PEER_SHA256SUMS"; then
 (cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 ||
   { cat "$D/PEER_SHA256_CHECK.log"; exit 2; }
fi
lake env lean --root="$D" -o "$D/E2605ExactE32PeriodWeakBSD.olean" "$D/E2605ExactE32PeriodWeakBSD.lean" > "$D/E2605ExactE32PeriodWeakBSD.replay.log" 2>&1 ||
   { echo "COMPILER_ERROR"; cat "$D/E2605ExactE32PeriodWeakBSD.replay.log"; exit 3; }
if grep -Eq 'sorryAx|error:' "$D/E2605ExactE32PeriodWeakBSD.replay.log"; then
  echo "BAD_AXIOM_OR_COMPILER_ERROR"; exit 4
fi
grep -Fq 'E2605_weakBSD_iff_exact_E32_CM_Gauss_period_zero' "$D/E2605ExactE32PeriodWeakBSD.replay.log" ||
  { echo "NO_EXACT_AUDIT"; exit 5; }
echo "KERNEL_CLEAN_TRUE_E2605_WEAK_BSD_IFF_EXACT_CM_E32_PERIOD_ZERO"
set +e
lake env lean --root="$D" "$D/E2605TruePeriodCloseAttack.lean" > "$D/E2605TruePeriodCloseAttack.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
 echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 6
fi
grep -Fq 'lowLevelE32H1Integral = 0' "$D/E2605TruePeriodCloseAttack.replay.log" ||
 { echo "MISSING_EXACT_PERIOD_HARD_GATE"; exit 7; }
echo "UNCONDITIONAL_E2605_WEAK_BSD=OPEN: exact CM E32 period cancellation NOT proved"
if ! test -s "$D/SHA256SUMS"; then
(cd "$D"; sha256sum E2605ExactE32PeriodWeakBSD.lean E2605TruePeriodCloseAttack.lean REPLAY.sh > SHA256SUMS)
fi
if ! test -s "$D/PEER_SHA256SUMS"; then
(
cd "$S"
sha256sum GPT6_DIRECT_GZK_BARRIER_20261201_2042/E2605TrueCentralMomentE32.lean GPT6_DIRECT_GZK_BARRIER_20261201_2042/E2605GaussNonzero.lean GPT6_DIRECT_GZK_BARRIER_20261201_2042/E2605ActualFourier.lean GPT6_HARDCLOSE_20261201_1655/K5000FirstMomentOnly.lean GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.lean > "$D/PEER_SHA256SUMS"
)
fi
(cd "$D"; sha256sum -c SHA256SUMS) > "$D/SHA256_CHECK.log"
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log"
echo "RELEASE: 1 new complete real BSD iff actual finite Gauss-character weighted E32 low-level CM Fourier period=0, 3 original theorem endpoints; E2605 exact cancellation and unrestricted BSD STILL OPEN."
