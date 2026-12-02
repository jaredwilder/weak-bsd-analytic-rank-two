#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
export LEAN_PATH="$D:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S"
cd "$D"
echo "PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --version
for f in SignedFourierSplit SignedSparsePanel BridgeToOriginalCell TailPositiveRational E2605QSmall E2605FarHeatPositive E2605FarMomentNonnegative GenericHeatPositive E2605NoFarError E2605OriginalNoFarError UniversalRealHeatPositive UniversalComplexHeatPositive; do
  "$B" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.replay.log" 2>&1 || { echo "BUILD_ERROR $f"; cat "$D/$f.replay.log"; exit 1; }
  if grep -Fq sorryAx "$D/$f.replay.log"; then
    echo "BAD_TRANSITIVE_AX=$f"; exit 2
  fi
  echo "CLEAN=$f"
done
echo "FROZEN ORIGINAL UNIVERSAL TARGET:"
set +e
"$B" "$D/FullBSDOriginalShot.lean" > "$D/FullBSDOriginalShot.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  echo "UNEXPECTED_FULL_SUCCESS: INDEPENDENT_MANUAL_AUDIT_REQUIRED"; exit 4
fi
grep -Fq 'FrickeLaw' "$D/FullBSDOriginalShot.replay.log"
grep -Fq 'unsolved goals' "$D/FullBSDOriginalShot.replay.log"
echo "FULL_ORIGINAL_TARGET=ERROR: universal Fricke identity and rank-jet lower/upper bounds OPEN"
echo "INDEPENDENT OTHER-AGENT REAL NODE RECEIPTS:"
grep -F 'KERNEL_CLEAN_ORIGINAL_REAL_GRID 618/618' "$S/gpt6-close-r2-20261201/REPLAY_REAL_GRID.full.log"
grep -F 'SCRIPT_EXIT=0' "$S/gpt6-close-r2-20261201/REPLAY_REAL_GRID.full.log"
echo "HASH_RECEIPTS:"
sha256sum SignedFourierSplit.lean SignedSparsePanel.lean BridgeToOriginalCell.lean TailPositiveRational.lean E2605QSmall.lean E2605FarHeatPositive.lean E2605FarMomentNonnegative.lean GenericHeatPositive.lean E2605NoFarError.lean E2605OriginalNoFarError.lean UniversalRealHeatPositive.lean UniversalComplexHeatPositive.lean FullBSDOriginalShot.lean REPLAY.sh > SHA256SUMS
sha256sum "$S/GPT6_HORNER_20261201_1405/GapEncoding.lean" "$S/gpt6-close-r2-20261201/SignedOriginalPanelCore.lean" "$S/gpt6-close-r2-20261201/E2605OriginalWitnessReduction.lean" "$S/GPT6_CLOSE_20261201_1312/ActualEulerTail.lean" "$S/GPT6_KERNEL_STRIKE_20261201_133x/KernelStrikeGrid.lean" > DEPENDENCIES_SHA256SUMS
echo "DONE: 12 new clean proof modules, standard axioms only, stronger E2605 far-tail positivity and true signed sparse panel bridge. UNIVERSAL BSD OPEN."
