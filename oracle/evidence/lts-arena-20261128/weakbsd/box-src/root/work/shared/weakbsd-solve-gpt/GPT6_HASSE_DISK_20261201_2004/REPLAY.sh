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
"$B" --version
for f in LinearZeroFree LinearZeroFreeComplexTime ActualMellinQuantitativeLower FrickeScaleSevenQuarters LargeScaleBSDRankZeroSevenQuarters; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 || { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$f.replay.log"; then
    echo "BAD_AXIOM_OR_COMPILER_ERROR=$f"; exit 2
  fi
  grep -Fq 'depends on axioms:' "$D/$f.replay.log" || { echo "NO_AXIOM_AUDIT=$f"; exit 3; }
  echo "KERNEL_CLEAN=$f"
done
set +e
"$B" --root="$D" "$D/FullBSDOriginalShot.lean" > "$D/FullBSDOriginalShot.replay.log" 2>&1
rc0=$?
"$B" --root="$D" "$D/FullBSDHasseAttack.lean" > "$D/FullBSDHasseAttack.replay.log" 2>&1
rc1=$?
set -e
if [ "$rc0" -eq 0 ] || [ "$rc1" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: STOP AND INDEPENDENT_MANUAL_AUDIT"; exit 4
fi
grep -Fq 'FrickeLaw' "$D/FullBSDOriginalShot.replay.log"
grep -Fq 'unsolved goals' "$D/FullBSDOriginalShot.replay.log"
grep -Fq 'FrickeLaw' "$D/FullBSDHasseAttack.replay.log"
grep -Fq 'unsolved goals' "$D/FullBSDHasseAttack.replay.log"
echo "FULL_ORIGINAL_WEAK_BSD: NOT_PROVED, universal Fricke / arbitrary-rank moments OPEN"
echo "SIBLING ACTUAL E2605 THIRD MOMENT:"
grep -F 'E2605_genuine_third_half_Mellin_moment_strictly_positive' "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.log"
(cd "$D" && sha256sum LinearZeroFree.lean LinearZeroFreeComplexTime.lean ActualMellinQuantitativeLower.lean FrickeScaleSevenQuarters.lean LargeScaleBSDRankZeroSevenQuarters.lean FullBSDOriginalShot.lean FullBSDHasseAttack.lean SUCCESS_LEAN_PATH resolve_deps.sh REPLAY.sh > SHA256SUMS)
sha256sum "$S/FEARLESS_LOCAL_FRIcke_20261201/PrimePowerHasse.lean" "$S/FEARLESS_LOCAL_FRIcke_20261201/LinearCoefficient.lean" "$S/FEARLESS_JENSEN_CLOSE_20261201/JensenDisk.lean" "$S/GPT6_SHARP_HEAT_20261201_1727/SharpHeat2.lean" "$S/GPT6_COMPLEX_ZERO_FREE_20261201_1930/ZeroFreeSharper.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.lean" > "$D/DEPENDENCIES_SHA256SUMS"
echo "RELEASE: 5/5 original modules clean, 2/2 literal full-target proof attempts FAIL for genuine mathematics; no sorryAx; complex Hasse zero-free r=9/50; complex-time ct>=7/4; universal Fricke rankzero iff; BSD OPEN."
