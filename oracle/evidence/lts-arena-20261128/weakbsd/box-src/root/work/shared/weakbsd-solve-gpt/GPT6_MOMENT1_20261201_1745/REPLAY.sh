#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_MOMENT1_20261201_1745
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_SHARP_HEAT_20261201_1727:$S/FEARLESS_PROOF_HARNESS_20261201:$S/FEARLESS_WALL_COMPILER_20261201:$S/FEARLESS_SIGN_VARIATION_20261201:$BASE:$S/GPT6_CAMPAIGN_20261130:$S/fearless-round3-build:$S/fearless-campaign-build:$S/fearless-build:$LEAN_PATH"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in E2605BSDOfM1 E2605SingleMomentWall E2605SingleRealMomentWall; do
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
echo "FULL_ORIGINAL_TARGET=ERROR: universal Fricke identity and rank moments OPEN"
echo "SIBLING ACTUAL K5000 THIRD MOMENT PROOF:"
grep -F 'sorryAx' "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.log" && exit 3 || true
grep -F 'E2605_genuine_third_half_Mellin_moment_strictly_positive' "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.log"
(cd "$D" && sha256sum E2605BSDOfM1.lean E2605SingleMomentWall.lean E2605SingleRealMomentWall.lean FullBSDOriginalShot.lean REPLAY.sh > SHA256SUMS)
sha256sum "$S/GPT6_HARDCLOSE_20261201_1655/K5000UnconditionalM3.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000OrderDichotomy.lean" "$S/GPT6_CLOSE_20261201_1312/GZKExplicit2605.lean" > "$D/DEPENDENCIES_SHA256SUMS"
echo "DONE: 3 CLEAN moment-one-reduction modules, numerical M3 unconditional; real M1 exact zero remains open; universal BSD OPEN."
