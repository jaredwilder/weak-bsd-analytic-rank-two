#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHARP_HEAT_20261201_1727
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/gpt6-close-r2-20261201:$S/FEARLESS_PROOF_HARNESS_20261201:$S/FEARLESS_WALL_COMPILER_20261201:$S/FEARLESS_SIGN_VARIATION_20261201:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in SharpHeat ZeroCountSharp SharpRemoteMoments SharpHeat2 ZeroCountSharp2 SharpRemoteMoments2 E2605SharpFar E2605FiniteGrid5000; do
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
echo "SIBLING ACTUAL 618 REAL GRID RECEIPTS:"
grep -F 'KERNEL_CLEAN_ORIGINAL_REAL_GRID 618/618' "$S/gpt6-close-r2-20261201/REPLAY_REAL_GRID.full.log"
grep -F 'SCRIPT_EXIT=0' "$S/gpt6-close-r2-20261201/REPLAY_REAL_GRID.full.log"
(
  cd "$D"
  sha256sum SharpHeat.lean ZeroCountSharp.lean SharpRemoteMoments.lean SharpHeat2.lean ZeroCountSharp2.lean SharpRemoteMoments2.lean E2605SharpFar.lean E2605FiniteGrid5000.lean FullBSDOriginalShot.lean REPLAY.sh > SHA256SUMS
)
sha256sum "$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500/UniversalComplexHeatPositive.lean" "$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510/ActualUniversalComplexHeat.lean" "$S/gpt6-close-r2-20261201/RationalExpSharpCore.lean" "$S/GPT6_CLOSE_20261201_1312/ActualEulerTail.lean" "$S/GPT6_AUDIT_20261201_1320/Audited2605Scale.lean" > "$D/DEPENDENCIES_SHA256SUMS"
echo "DONE: 8 own CLEAN Lean modules, zero sorryAx, 64x/2x temperature cutoff improvement, original BSD still OPEN."
