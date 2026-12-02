#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
source "$S/CROSS_CLOSE_MORNING_20261202/ENV.sh"
D=$S/GPT6_DEC2_BSD_GLOBAL_KUMMER_HARDWALL_20261202_1620
export LEAN_PATH="$D:$S/CROSS_CLOSE_MORNING_20261202:$S/GPT62_MORNING_INDEPENDENT_20261202:$LEAN_PATH"
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$D" && sha256sum -c SHA256SUMS) | tee "$D/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$D/PEER_SHA256SUMS") | tee "$D/PEER_SHA256_CHECK.log"
mods=(KummerTwoIndependentFromRank3 KummerThreeIndependentFromRank3 ActualRationalContinuousCocycles ActualK71FiniteNormalSelection RankTwoSelmerHardWall)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILE $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
expected=(
 independent_pair_of_card_four
 true_E2605_K71_two_independent_rational_kummer_classes
 true_E2605_K71_independent_CONTINUOUS_kummer_classes
 independent_triple_of_card_ten
 true_E2605_K71_three_independent_rational_kummer_classes
 true_E2605_K71_three_independent_CONTINUOUS_kummer_classes
 true_E2605_K71_two_locally_constant_independent_cocycles
 true_E2605_K71_exists_nonzero_residual_functional
 true_E2605_K71_finite_normal_SEED_TEST_from_rational_points
 true_E2605_K71_rational_Kummer_image_not_two_generated
 true_E2605_first_moment_zero_of_ONLY_rank_two_global_control
 true_E2605_weakBSD_of_ONLY_rank_two_global_control
)
for t in "${expected[@]}"; do
  grep -Fq "$t' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $t"; exit 1; }
done
echo 'E2605_TRUE_RANK3_THREE_CONTINUOUS_KUMMER_FINITE_NORMAL_RATIONAL_SEED_SELECTION_AND_RANKTWO_BSD_IFF_WALL__5_MODULES_12_AUDITS__KERNEL_PASS_BSD_OPEN'
