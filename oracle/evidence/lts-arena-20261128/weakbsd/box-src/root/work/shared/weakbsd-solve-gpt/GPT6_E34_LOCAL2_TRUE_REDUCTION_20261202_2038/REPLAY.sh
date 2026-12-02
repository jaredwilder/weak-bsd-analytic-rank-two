#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_E34_LOCAL2_TRUE_REDUCTION_20261202_2038"
source "$S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh"
export LEAN_PATH="$D:$LEAN_PATH"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$D"; sha256sum -c SOURCE_SHA256SUMS) > "$D/SOURCE_SHA256_CHECK.log" 2>&1 || { cat "$D/SOURCE_SHA256_CHECK.log"; exit 1; }
cd "$BSD_REPO"
while read -r M; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || {
    echo "FAIL_COMPILE $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq "sorryAx|error:|declaration uses .sorry." "$D/$M.replay.log"; then
    echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done < "$D/MODULES.txt"
for th in \
 'fourth_power_ne_exp_six' \
 'never_multiplicative_of_c4_val_six' \
 'no_scaled_E34_integral_change_at_two' \
 'no_actual_E34_integral_change_with_scale_two' \
 'actual_E34_minimal_cannot_have_good_reduction' \
 'actual_E34_minimal_has_additive_reduction' \
 'actual_E34_at_rational_prime_two_is_additive' \
 'true_E34_actual_bad2_ppow_zero' \
 'trueChi136Int' \
 'trueChi136Int_prime' \
 'true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist' \
 'true_E34_original_HasseWeil_LSeries_eq_genuine_136_twist' \
 'actual_E32_additive_shift_series_summable' \
 'actual_E34_HasseWeil_LSeries_true_primitive136_Fourier' \
 'trueCMWeight136_residue' \
 'true_E34_CM_theta_Fourier_coefficient' \
 'true_E34_CM_theta_is_actual_HasseWeil_heat' \
 'true_E34_theta_mellin_is_entire' \
 'true_E34_actual_HasseWeil_has_analytic_continuation'; do
  grep -Fq "$th' depends on axioms:" "$D"/*.replay.log || { echo "MISSING_AXIOM_AUDIT $th"; exit 1; }
done
echo 'E34_NATIVE_CM_THETA_ENTIRE_ANALYTIC_CONTINUATION_AND_ALL_N_TWIST_KERNEL_PASS__CENTRAL_ZERO_SECOND_DERIVATIVE_OPEN'
