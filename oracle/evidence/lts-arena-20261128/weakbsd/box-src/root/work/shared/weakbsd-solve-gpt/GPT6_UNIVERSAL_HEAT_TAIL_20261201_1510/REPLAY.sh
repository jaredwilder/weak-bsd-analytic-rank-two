#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
PIN=$(git rev-parse HEAD)
test "$PIN" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
echo "FORMALCONJECTURES_COMMIT=$PIN"
lean --version
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458:/root/work/shared/weakbsd-solve-gpt/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt:${LEAN_PATH:-}"
MODULES=(UniversalHeatTail ActualUniversalComplexHeat UniversalHeatQuantitative UniversalFrickeSign E2605FastAllCoefficients SingleCoordinateRoot TwoRootSum OneDimensionalCM E2605FastOneDimAllCoefficients FastSeparateSmall FastSeparateLarge)
for mod in "${MODULES[@]}"; do
  echo "BEGIN $mod"
  if [ "${REUSE_VERIFIED:-0}" = "1" ] && [ -s "$D/$mod.olean" ] && [ -s "$D/$mod.replay.log" ]; then
    echo "REUSE_PREVIOUS_LEAN_KERNEL_ARTIFACT $mod"
  else
    lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.replay.log" 2>&1 || {
      echo "LEAN_FAILURE $mod"; tail -70 "$D/$mod.replay.log"; exit 1;
    }
  fi
  python3 "$D/check_axioms.py" "$D/$mod.lean" "$D/$mod.replay.log" || exit 1
  echo "PASS $mod"
done
echo 'CLEAN_PROOF_MODULES 11/11'
echo 'BEGIN EXACT FULL TARGET ATTACK (EXPECTED FAILURE)'
set +e
lake env lean "$D/FullTargetLiteralAttack.lean" > "$D/FullTargetLiteralAttack.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then echo 'UNEXPECTED_FULL_TARGET_SUCCESS — inspect axioms'; exit 2; fi
grep -q 'could not close the goal' "$D/FullTargetLiteralAttack.replay.log" || { echo 'Unexpected failure mode'; tail -40 "$D/FullTargetLiteralAttack.replay.log"; exit 1; }
echo "EXPECTED_FULL_BSD_ATTACK_FAILURE exit=$rc"
echo 'OPEN: analytic continuation and universal central rank equality.'
echo 'AUDIT_PASS (this does NOT imply BSD proof)'
