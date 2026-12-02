#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_COMPLEX_ZERO_FREE_20261201_1930
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_SHARP_HEAT_20261201_1727:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in ZeroFreeQuadratic ZeroFreeActualFourier ZeroFreeRightHalfPlane ZeroFreeComplexTime ZeroFreeSharper ZeroFreeComplexTime2; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 || { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$f.replay.log"; then
    echo "BAD_AXIOM_OR_COMPILER_ERROR=$f"; exit 2
  fi
  echo "CLEAN=$f"
done
echo "FROZEN ORIGINAL UNIVERSAL BSD TARGET:"
set +e
"$B" --root="$D" "$D/FullBSDOriginalShot.lean" > "$D/FullBSDOriginalShot.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 4
fi
grep -Fq 'FrickeLaw' "$D/FullBSDOriginalShot.replay.log"
grep -Fq 'unsolved goals' "$D/FullBSDOriginalShot.replay.log"
echo "FULL_ORIGINAL_TARGET=ERROR: universal Fricke identity, central low-rank and upper-rank moment gates OPEN"
echo "INDEPENDENT ALL-128 TRUE E2605 M3 RECEIPT:"
grep -F 'E2605_genuine_third_half_Mellin_moment_strictly_positive' "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.log"
(cd "$D" && sha256sum ZeroFreeQuadratic.lean ZeroFreeActualFourier.lean ZeroFreeRightHalfPlane.lean ZeroFreeComplexTime.lean ZeroFreeSharper.lean ZeroFreeComplexTime2.lean FullBSDOriginalShot.lean REPLAY.sh > SHA256SUMS)
sha256sum "$S/GPT6_SHARP_HEAT_20261201_1727/SharpHeat2.lean" "$S/FearlessUniversalFourier.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.lean" > "$D/DEPENDENCIES_SHA256SUMS"
echo "DONE: 6 NEW kernel-clean universal complex zero-free modules. Radius 1/7, Re(D)>=3/28, complex time c*Re(w)>=2. UNRESTRICTED BSD OPEN."
