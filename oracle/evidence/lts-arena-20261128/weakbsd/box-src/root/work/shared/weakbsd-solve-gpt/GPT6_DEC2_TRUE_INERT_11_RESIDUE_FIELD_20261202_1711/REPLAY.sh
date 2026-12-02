#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711"
source "$S/GPT6_DEC2_SEED_SATURATION_20261202_1638/ENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641:$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221:$S/GPT6_HARDCLOSE_20261201_1655:$LEAN_PATH"
test "$(git -C "$R" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
mods=(TrueF121AffineCount TrueF121PointGroup TrueF121IntegralReduction TrueElevenPrimeEuler TrueElevenArithmeticBridge TrueElevenIntegralLocalRelease)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay.log" 2>&1 || { echo "COMPILER_FAILED $M"; tail -100 "$TGT/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$TGT/$M.replay.log"; then echo "AXIOM_FAILED $M"; tail -100 "$TGT/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'actual_E2605_coefficient_mod11' \
 'true_E2605_F121_affine_solution_count' \
 'actual_E2605_native_equation_iff' \
 'actual_E2605_points_equiv_F121_solutions' \
 'true_E2605_reduction_over_F121_group_cardinality' \
 'true_E2605_inert_11_Frobenius_square_trace' \
 'true_E2605_integral_reduction_at_11_is_E11' \
 'true_E2605_integral_reduction_at_11_nonsingular' \
 'true_original_E2605_coefficient_11_zero' \
 'true_character_31_inert_at_11' \
 'true_aux80755_coefficient_11_zero' \
 'true_E2605_E80755_prime_11_inert_Euler' \
 'true_E2605_K31_inert_11_ELLIPTIC_GROUP_EULER_BRIDGE' \
 'true_E2605_F121_three_divides_elliptic_group_card' \
 'true_E2605_p11_exact_local_data' \
 'true_E2605_K31_inert11_INTEGRAL_GROUP_LOCAL_EULER_FULL_CLOSE'; do
  grep -Fq "$T' depends on axioms:" "$TGT"/*.replay.log || { echo "MISSING_THEOREM_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_TRUE_F121_INTEGRAL_REDUCTION_ELLIPTIC_GROUP_144_LOCAL_EULER_KERNEL_PASS'
