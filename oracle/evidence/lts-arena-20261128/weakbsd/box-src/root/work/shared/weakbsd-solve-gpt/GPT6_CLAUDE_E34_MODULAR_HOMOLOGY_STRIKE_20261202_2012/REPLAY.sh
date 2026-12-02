#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_CLAUDE_E34_MODULAR_HOMOLOGY_STRIKE_20261202_2012"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$D/SOURCE_SHA256SUMS") > "$D/SOURCE_SHA256_CHECK.log" 2>&1 || { cat "$D/SOURCE_SHA256_CHECK.log"; exit 1; }
export LEAN_PATH="$S:$LEAN_PATH"
cd "$BSD_REPO"
while read -r M; do
  echo "START $M"
  lake env lean --root="$S" -o "$S/$M.olean" "$S/$M.lean" > "$D/$M.replay.log" 2>&1 || {
    echo "FAIL_COMPILE $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq "sorryAx|error:|declaration uses .sorry." "$D/$M.replay.log"; then
    echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done < "$D/MODULES.txt"
for th in \
 'exact_integer_witness' \
 'actual_conductor136_Manin_integer_cancellation' \
 'Sidx_matches_SL2_right_action' \
 'Uidx_matches_SL2_right_action' \
 'U2idx_matches_SL2_right_action' \
 'all_rows_are_actual_SL2_Manin_relations' \
 'exact_34_twist_period_for_all_modular_symbols' \
 'everyCharacterPathValid' \
 'everyEdgeBottomValid' \
 'true_Farey136_twist_vector' \
 'true_E34_actual_quadratic_character_Farey_period_cancellation' \
 'true_E34_actual_complex_quadratic_character_Farey_period_cancellation' \
 'true_chi136_is_chi8_times_jacobi17'; do
  grep -Fq "$th' depends on axioms:" "$D"/*.replay.log || { echo "MISSING_AXIOM_AUDIT $th"; exit 1; }
done
echo 'E34_COMPLEX_MANIN_CHI136_FAREY_HOMOLOGY_KERNEL_SUCCESS_NOT_YET_LVALUE'
