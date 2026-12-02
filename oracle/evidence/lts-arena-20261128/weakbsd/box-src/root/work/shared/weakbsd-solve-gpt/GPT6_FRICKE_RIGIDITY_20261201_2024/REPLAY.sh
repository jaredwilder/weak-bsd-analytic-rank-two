#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_FRICKE_RIGIDITY_20261201_2024
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT6_HASSE_DISK_20261201_2004:$S/FEARLESS_JENSEN_CLOSE_20261201:$BASE"
h=$(git -C "$P" rev-parse HEAD)
echo "PINNED_GIT=$h"
test "$h" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
"$B" --version
for f in NoLargeScaleE2605 ExactE2605FrickeUniqueness CuspSimpleZero; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 ||
    { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$f.replay.log"; then
    echo "BAD_AXIOM_OR_COMPILER_ERROR=$f"; exit 2
  fi
  grep -Fq 'depends on axioms:' "$D/$f.replay.log" ||
    { echo "NO_AXIOM_AUDIT=$f"; exit 3; }
  echo "KERNEL_CLEAN=$f"
done
set +e
"$B" --root="$D" "$D/E2605UnconditionalTarget.lean" > "$D/E2605UnconditionalTarget.replay.log" 2>&1
rc_special=$?
"$B" --root="$D" "$D/FullBSDOriginalShot.lean" > "$D/FullBSDOriginalShot.replay.log" 2>&1
rc_full=$?
set -e
if [ "$rc_special" -eq 0 ] || [ "$rc_full" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 4
fi
grep -Fq 'Real.log t * FearlessExplicit2605.F t = 0' "$D/E2605UnconditionalTarget.replay.log"
grep -Fq 'FrickeLaw' "$D/FullBSDOriginalShot.replay.log"
grep -Fq 'unsolved goals' "$D/FullBSDOriginalShot.replay.log"
echo "ACTUAL_E2605_TARGET=OPEN: exact first central real Mellin moment must vanish"
echo "ORIGINAL_ALL_CURVES_WEAK_BSD_TARGET=OPEN: universal Fricke/rank moments"
echo "CREDIT SIBLINGS' TRUE GZK GATES:"
grep -F 'E2605_genuine_third_half_Mellin_moment_strictly_positive' "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.log" | head -1
grep -F 'primeClass3_order_eq_three' "$S/GPT6_CM_3TORSION_20261201_1929/CMClassRelease.log" | head -1
(
 cd "$D"
 sha256sum NoLargeScaleE2605.lean ExactE2605FrickeUniqueness.lean CuspSimpleZero.lean E2605UnconditionalTarget.lean FullBSDOriginalShot.lean REPLAY.sh > SHA256SUMS
)
sha256sum "$S/FEARLESS_CROSSING_FALSIFICATION_20261201/FrickeRigidity.lean" "$S/FEARLESS_CROSSING_FALSIFICATION_20261201/UniqueFrickeControl.lean" "$S/FearlessExplicit2605.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000OrderDichotomy.lean" "$S/GPT6_HASSE_DISK_20261201_2004/FrickeScaleSevenQuarters.lean" "$S/GPT6_HASSE_DISK_20261201_2004/LinearZeroFreeComplexTime.lean" "$S/GPT6_GZK_FULLSTRIKE_20261201_1905/TunnellExactSolutionCard.lean" "$S/GPT6_HEEGNER_SCALE_20261201_2010/E2605HeegnerArithmeticRelease.lean" > "$D/DEPENDENCIES_SHA256SUMS"
echo "DONE: 3 original KERNEL-CLEAN modules; all wrong E2605 Fricke scales and signs excluded; all-E Fourier cusp order exactly1; exact E2605 H1 and full universal BSD still OPEN."
