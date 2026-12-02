#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DEC2_CLEAN_ALL_KOLYVAGIN_CM31_20261202_1804"
source "$S/CROSS_CLOSE_MORNING_20261202/NUMENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_DEC2_ALL_INERT_CM31_RESIDUES_20261202_1741:$S/GPT6_DEC2_CM31_INERT11_INTEGRAL_RING_FIELD_20261202_1730:$S/GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641:$S/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622:$LEAN_PATH"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
cd "$BSD_REPO"
mods=(
 AllGoodKolyvaginIntegralReductionFixed
 TrueCM31NumberFieldOrderBridge
 TrueCM31TraceNorm
 RatDen31
 Parity31
 TrueCM31FullRingOfIntegers
 TrueCM31ActualIntegerResidue
 TrueCM31NativeNumberfieldReduction
 TrueCM31ActualPrimePlace
 TrueCM31HeightOneResidueField
 TrueCM31AdicDiscriminantUnit
 TrueCM31LocalCompletedValue
 GoodReductionUnitCriterion
 TrueCM31LocalCompletedGoodReduction
 GoodReductionMinimalChoice
 TrueCM31LocalPolynomialGood
 TrueCM31GlobalLFunctionNativeLocalFactor
 TrueCM31CompletionResidueInjection
 TrueCM31LocalDensity
 TrueCM31CompletionResidueSurjective
 TrueCM31LocalPolynomialExactNorm
)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$TGT/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$TGT/$M.replay.log"; then echo "FAIL_AXIIOM $M"; tail -65 "$TGT/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for theorem in \
 'true_E2605_integral_discriminant' \
 'true_Kolyvagin3_prime_coprime_bad_discriminant' \
 'true_E2605_discriminant_nonzero_mod_p' \
 'true_E2605_original_discriminant_nonzero_all_inert_fields' \
 'true_E2605_every_Kolyvagin3_prime_actual_field_and_good_reduction' \
 'orderToField_injective' \
 'omegaInField_integral_polynomial' \
 'omegaInField_isIntegral' \
 'orderToField_isIntegral' \
 'true_CM31_order_into_actual_ring_of_integers_injective' \
 'rational_31_square_integral_forces_integer' \
 'int_parity_discriminant31' \
 'true_CM31_algebra_trace_formula' \
 'true_CM31_algebra_norm_formula' \
 'true_CM31_integral_trace_integer' \
 'true_CM31_integral_norm_integer' \
 'true_CM31_all_integral_field_elements_in_quadratic_order' \
 'true_CM31_full_ring_of_integers_surjective' \
 'true_CM31_order_equiv_actual_ringOfIntegers' \
 'true_CM31_numberfield_principal_prime_ideal_transported' \
 'true_CM31_actual_ringOfIntegers_modp_ring_equiv' \
 'true_CM31_actual_ringOfIntegers_residue_card' \
 'true_CM31_actual_integer_ring_all_Kolyvagin_prime_residue_fields' \
 'true_E2605_native_quadratic_field_reduction_agrees' \
 'true_E2605_native_numberfield_discriminant_nonzero_all_inert' \
 'true_CM31_actual_inert_prime_ideal_maximal' \
 'true_E2605_all_true_Kolyvagin_primes_native_numberfield_good_reduction' \
 'true_E2605_Kolyvagin_height_one_asIdeal' \
 'true_E2605_Kolyvagin_height_one_ideal_absNorm' \
 'true_CM31_Kolyvagin_prime_unique_above_p' \
 'true_CM31_E2605_inert_places_native_good_reduction' \
 'true_CM31_actual_local_prime_residueField_card' \
 'true_E2605_native_LOCAL_residueField_model_agrees' \
 'true_E2605_actual_local_prime_residueField_smooth' \
 'true_CM31_E2605_actual_global_discriminant_not_inert_prime' \
 'true_CM31_E2605_original_delta_adic_norm_ONE' \
 'true_CM31_E2605_actual_Kolyvagin_place_COMPLETION_UNIT_DELTA' \
 'true_CM31_E2605_delta_TRUE_COMPLETED_VALUATION_ONE' \
 'true_integral_model_unit_discriminant_is_minimal' \
 'true_integral_model_unit_discriminant_HAS_GOOD_REDUCTION' \
 'true_CM31_completed_dvr_valuation_eq_one_of_valued_one' \
 'true_CM31_completed_original_delta_eq_embedded' \
 'true_CM31_E2605_completed_valuation_of_delta_one' \
 'true_CM31_E2605_ACTUAL_COMPLETED_HAS_GOOD_REDUCTION' \
 'true_good_reduction_of_minimal_choice' \
 'true_good_reduction_of_mathlib_chosen_minimal_model' \
 'true_CM31_E2605_ACTUAL_CHOSEN_MINIMAL_MODEL_HAS_GOOD_REDUCTION' \
 'true_CM31_E2605_ACTUAL_PADIC_LOCAL_EULER_GOOD_BRANCH' \
 'true_CM31_GLOBAL_E2605_native_completion_exactly_same_model' \
 'true_CM31_global_E2605_ACTUAL_LFUNCTION_COMPLETED_GOOD_REDUCTION' \
 'true_CM31_global_E2605_ACTUAL_LFUNCTION_LOCAL_FACTOR_QUADRATIC' \
 'globalIntegersToCompletedResidue_kernel_contains_p' \
 'true_global_residue_into_completed_residue_INJECTIVE' \
 'true_CM31_Fp2_into_actual_completed_residue_INJECTIVE' \
 'true_CM31_completed_norm_lt_one_iff_valuation_lt_one' \
 'true_CM31_numberfield_dense_integral_residue_approximation' \
 'true_CM31_integral_local_approximation' \
 'true_CM31_global_residue_to_completion_SURJECTIVE' \
 'true_CM31_Fp2_EQUIV_actual_completed_residue' \
 'true_CM31_ACTUAL_completed_residue_field_card_EXACT_p_squared' \
 'true_CM31_GLOBAL_E2605_ACTUAL_LOCAL_EULER_Q_IS_p_SQUARED' \
 'true_CM31_E2605_NATIVE_LFUNCTION_LOCAL_NORM_IDENTITY'; do
  grep -Fq "$theorem' depends on axioms:" "$TGT"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $theorem"; exit 1; }
done
echo 'E2605_CM31_TRUE_COMPLETED_LOCAL_RESIDUE_Fp2_EQUIV_AND_NATIVE_LFUNCTION_QpSQUARED_KERNEL_PASS'
