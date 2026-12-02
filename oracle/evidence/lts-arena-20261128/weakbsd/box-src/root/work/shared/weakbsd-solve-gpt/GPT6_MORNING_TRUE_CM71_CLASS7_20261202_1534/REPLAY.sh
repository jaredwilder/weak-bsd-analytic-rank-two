#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_MORNING_TRUE_CM71_CLASS7_20261202_1534"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
# No peer dependencies without a manifest receipt
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
export LEAN_PATH="$D:$S/GPT6_MORNING_SELMER_P3_CM71_20261202_1530:$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221:$S/GPT6_KERNEL_WALL_STRIKE_20261202_0221:$S/CM71_AUTOMATION_IDEAL:$S/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252:$(cat "$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/POINT_SUCCESS_LEAN_PATH")"
cd "$BSD_REPO"
mods=(PrimeSevenFoundation PrimeSevenPower PrimeSevenNonprincipal PrimeClassSeven IndependentSevenPeerFusion)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'norm71_square' \
 'norm71_eq_zero_iff_zero' \
 'norm71_mul' \
 'rootZero' \
 'rootOne' \
 'true_CM71_prime2_factorization' \
 'alpha_conjugate_norm' \
 'kernel128_eq_alpha' \
 'prime_seven_le_alpha' \
 'alpha_sevenfold_integer_identity' \
 'alpha_mem_prime_seven' \
 'true_CM71_prime_seventh_power_principal' \
 'true_CM71_no_element_norm_two' \
 'true_CM71_P_not_principal' \
 'true_CM71_fractional_P_isUnit' \
 'TRUE_CM71_class_group_element_order_seven' \
 'TRUE_CM71_seven_distinct_ideal_classes' \
 'true_CM71_independent_P_equals_peer_prime' \
 'true_CM71_independent_class_definitions_equal' \
 'true_CM71_independent_order7_double_kernel_audit'; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_TRUE_CM71_IDEAL_CLASS_ORDER_SEVEN_INDEPENDENT_DOUBLE_KERNEL_PASS'
