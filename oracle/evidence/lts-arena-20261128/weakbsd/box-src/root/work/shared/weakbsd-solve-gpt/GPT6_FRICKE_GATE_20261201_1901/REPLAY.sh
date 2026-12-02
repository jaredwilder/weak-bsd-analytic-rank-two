#!/usr/bin/env bash
# Exact user mandate: target-directed, no-IOU kernel proof harness.
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_FRICKE_GATE_20261201_1901
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/gpt6-close-r2-20261201:$S/GPT6_SHARP_HEAT_20261201_1727:$S/FEARLESS_LOCAL_FRIcke_20261201:$S/FEARLESS_SIGN_VARIATION_20261201:$S/FEARLESS_WALL_COMPILER_20261201:$S/FEARLESS_PROOF_HARNESS_20261201:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S"
echo "PINNED_GIT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in LargeScaleFricke OddFEFirstJetNoGo LargeScaleBSDRankZero FullBSDScalePartition; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 ||
    { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$f.replay.log"; then
    echo "BAD_AXIOM_OR_COMPILER_ERROR=$f"; exit 2
  fi
  echo "CLEAN=$f"
done
echo "FROZEN ORIGINAL UNIVERSAL TARGET:"
set +e
"$B" --root="$D" "$D/FullUnrestrictedStrike.lean" > "$D/FullUnrestrictedStrike.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 4
fi
grep -Fq 'AllFrickeAvailability' "$D/FullUnrestrictedStrike.replay.log"
grep -Fq 'AllSmallScaleWeakBSD' "$D/FullUnrestrictedStrike.replay.log"
grep -Fq 'HighScaleArithmeticRankZero' "$D/FullUnrestrictedStrike.replay.log"
grep -Fq 'unsolved goals' "$D/FullUnrestrictedStrike.replay.log"
echo "ORIGINAL_WEAK_BSD: NOT PROVED; THREE FORMAL GATES IDENTIFIED"
echo "PEER E2605 CRITICAL AUDIT:"
grep -F 'CRITICAL_SEVEN_KERNEL_REPLAY_SUCCESSFUL' "$S/GPT6_HARDCLOSE_20261201_1655/REPLAY_CRITICAL.full.log"
grep -F 'SCRIPT_EXIT=0' "$S/GPT6_HARDCLOSE_20261201_1655/REPLAY_CRITICAL.full.log"
(
 cd "$D"
 sha256sum LargeScaleFricke.lean OddFEFirstJetNoGo.lean LargeScaleBSDRankZero.lean FullBSDScalePartition.lean FullUnrestrictedStrike.lean REPLAY.sh > SHA256SUMS
)
sha256sum "$S/GPT6_SHARP_HEAT_20261201_1727/SharpHeat2.lean" "$S/FEARLESS_SIGN_VARIATION_20261201/UniversalZeroCap.lean" "$S/GPT6_HARDCLOSE_20261201_1655/K5000FirstMomentOnly.lean" "$S/FEARLESS_LOCAL_FRIcke_20261201/LocalFricke.lean" > "$D/PEER_SHA256SUMS"
echo "DONE: FOUR NEW KERNEL-CLEAN MATHEMATICAL MODULES. ORIGINAL BSD OPEN."
