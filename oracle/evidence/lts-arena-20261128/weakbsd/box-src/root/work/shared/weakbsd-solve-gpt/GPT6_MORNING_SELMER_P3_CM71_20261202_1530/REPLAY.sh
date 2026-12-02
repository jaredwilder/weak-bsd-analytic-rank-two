#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_MORNING_SELMER_P3_CM71_20261202_1530"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
export LEAN_PATH="$D:$S/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252:$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221:$S/GPT6_KERNEL_WALL_STRIKE_20261202_0221:$(cat "$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/POINT_SUCCESS_LEAN_PATH")"
(cd "$D" && sha256sum -c SHA256SUMS) | tee "$D/SHA256_CHECK.log"
(cd "$S" && sha256sum -c "$D/PEER_SHA256SUMS") | tee "$D/PEER_SHA256_CHECK.log"
(cd "$S/GPT6_OVERNIGHT_HARDCLOSE_20261202_0127" && sha256sum -c SHA256SUMS) > "$D/OVERNIGHT_SHA256_CHECK.log"
cd "$BSD_REPO"
mods=(CM71GoodPrimeSelection ActualCM71HeegnerComplex CM71TrueSevenPointNorm CM71PrimeSeven CM71NormDomain CM71PrimeClassSeven CM71ClassOrbitSeven CM71Prime2Maximal MorningCM71Release)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -50 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXION_OR_ERROR $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
expected=(
  progression_refines_old true_CM71_inertness true_two_field_p3_local_selection infinitely_many_two_field_p3_local_primes true_CM71_E2605_reduced_order_exact_three always_larger_two_field_p3_local_prime
  true_CM71_seven_tau_upper_half true_CM71_seven_tau_quadratic
  true_CM71_seven_Heegner_point_group_norm true_CM71_complete_seven_prime_three_local_package
  true_CM71_prime2_seventh_power_principal
  norm71_mul norm71_not_two norm71_eq_zero_iff_zero norm71_plus_ten
  true_CM71_prime2_not_principal fractional_P2_isUnit primeClass71_not_one primeClass71_pow_seven_one true_CM71_prime_ideal_class_exact_order_seven
  true_CM71_seven_distinct_class_powers true_CM71_prime_class_not_cube_one true_CM71_seven_class_cyclic_subgroup_card
  actual_CM71_prime2_kernel_eq actual_CM71_prime2_maximal actual_CM71_prime2_residue_card
  true_CM71_E2605_seven_class_Heegner_and_exact_local_p3 true_CM71_prime2_maximal_with_exact_order_seven true_CM71_Heegner_p3_infinitely_many
)
for t in "${expected[@]}"; do
   grep -Fq "$t' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $t"; exit 1; }
done
echo 'MORNING_CM71_ACTUAL_ORDER7_CLASSGROUP_TRUE_E2605_SEVEN_POINT_NORM_AND_INFINITE_EXACT_P3_REPLAY_KERNEL_CLEAN_9_9_29_AUDITS__BSD_OPEN'
