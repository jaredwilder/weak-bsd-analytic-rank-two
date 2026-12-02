#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555
source "$D/ENV.sh"
cd "$BSD_REPO"
gitrev=$(git rev-parse HEAD)
test "$gitrev" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
echo "PINNED_GIT_REV=$gitrev"
lean --version
modules=(LinearCMCoeffBound LinearCMFourierTail E2605Tail71679 FastGrid71679 ShortGridIntegral71679 E2605FastSparseAllCutoffs Short21BSD71679 VariablePanelCertificate HybridGrid25K VariableCellSound HybridVariableCellsSound Hybrid25KConditionalClose)
for mod in "${modules[@]}"; do
  echo "BEGIN $mod"
  lake env lean --root="$D" -o "$D/$mod.olean" "$D/$mod.lean" > "$D/$mod.replay.log" 2>&1 || { echo "LEAN_FAIL $mod"; tail -65 "$D/$mod.replay.log"; exit 1; }
  python3 "$D/check_axioms.py" "$D/$mod.lean" "$D/$mod.replay.log" || { echo "AXIOM_AUDIT_FAILED $mod"; exit 1; }
  echo "CLEAN $mod"
done
echo CLEAN_PROOF_MODULES_12_OF_12
echo BEGIN_LITERAL_UNCHANGED_FULL_BSD_TARGET
set +e
lake env lean "$D/FullTargetLiteralAttack.lean" > "$D/FullTargetLiteralAttack.replay.log" 2>&1
rc=$?
set -e
if [ "$rc" -eq 0 ]; then
  echo 'UNEXPECTED FULL TARGET EXIT0: check imported axioms/sorryAx; manual audit mandatory'
  exit 2
fi
grep -q 'could not close the goal' "$D/FullTargetLiteralAttack.replay.log" || { echo 'Unexpected failure mode in global target'; tail -65 "$D/FullTargetLiteralAttack.replay.log"; exit 1; }
echo "EXPECTED_UNCHANGED_GLOBAL_BSD_FAILURE_EXIT=$rc"
echo 'OPEN: arbitrary curve analytic continuation and equality of analytic central order to Mordell-Weil rank.'
echo 'VERDICT 12 KERNEL-CLEAN AUXILIARY MODULES; UNRESTRICTED BSD STILL OPEN; E2605 CONDITIONAL ON GZK + FINITE SIGNED FOURIER CHECKS.'
echo 'AUDIT_PASS_NOT_BSD'
