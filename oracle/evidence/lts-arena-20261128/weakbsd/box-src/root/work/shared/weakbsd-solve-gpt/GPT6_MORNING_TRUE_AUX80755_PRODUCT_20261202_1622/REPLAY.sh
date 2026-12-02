#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622"
source "$S/CROSS_CLOSE_MORNING_20261202/NUMENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_HARDCLOSE_20261201_1655:$LEAN_PATH"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
cd "$BSD_REPO"
mods=(AuxProductActual AuxProductOrder ActualQuadraticTwist31 K31TwistModel ActualTwoCurveFrontier K31RationalThreeTrace ActualK31Rank3Obstruction)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$TGT/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$TGT/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -65 "$TGT/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for theorem in \
 'auxiliary_nonzero_actual_value' \
 'true_E2605_L_center_zero' \
 'true_E2605_first_derivative_formula' \
 'actual_product_derivative_formula' \
 'actual_product_first_derivative_zero_iff' \
 'actual_E2605_E80755_twist_product_full_analytic_gate' \
 'actual_product_central_order_preserved' \
 'actual_product_order_three_iff_first_moment_zero' \
 'actual_product_exact_order_one_or_three' \
 'actual_twist_pair_rank_three_final_analytic_frontier' \
 'actual_E80755_coeff_exact_CM31_quadratic_twist' \
 'true_sqrt_minus31' \
 'true_E80755_is_actual_K31_quadratic_twist_of_E2605' \
 'ACTUAL_CM31_TWO_CURVE_ARITHMETIC_ANALYTIC_FRONTIER' \
 'fixed_point_lift31' \
 'trace_lift31' \
 'rational_three_division_descends31' \
 'quotientEmb31_injective' \
 'true_E2605_rank_three_mod3_injects_into_K31' \
 'TRUE_K31_E2605_RANK3_AND_ACTUAL_RANKZERO_TWIST_PACKAGE'; do
  grep -Fq "$theorem' depends on axioms:" "$TGT"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $theorem"; exit 1; }
done
echo 'E2605_K31_TRUE_RANK3_QUADRATIC_TWIST_AUX80755_RANKZERO_BSD_GATE_KERNEL_PASS'
