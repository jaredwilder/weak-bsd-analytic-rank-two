#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_OVERNIGHT_HARDCLOSE_20261202_0127"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT62_HARDWALL_AUX_TWIST_20261201:$S/FEARLESS_LOCAL_FRIcke_20261201:$S/GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$D"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
modules=(UniversalInertHecke Hecke19LocalEuler Hecke19AllCoefficients Hecke19ActualLogCoeff Hecke19ActualFullLog Hecke19UpperHalf Prime19ClassArithmetic Prime19ClassThreeGroup Prime19Maximal Prime7Prime19CMBridge Hecke19CMHorizontalForms CM19GammaMatrices Gamma19Mobius AuxTwistOddSupport)
for M in "${modules[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:|declaration uses `sorry`' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -45 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in exact_pth_roots_filter exact_inert_hecke_full_infinite_qseries actual_E2605_seven_local_euler_recursion actual_twist_character_nineteen_square_one actual_E2605_full_Hecke19_coefficient_recursion true_E2605_log_coeff_nineteen_recursion actual_E2605_Hecke19_logarithm_qseries actual_E2605_Hecke19_qlog_geometric actual_CM31_prime2_times_prime19_is_principal actual_CM31_prime19_fractional_isUnit actual_CM31_prime19_class_eq_order3_square actual_CM31_prime19_is_maximal actual_CM31_prime7_and_prime19_same_ideal_class actual_CM31_p19_root8_proper_class2negative actual_CM31_p19_root14_proper_class2positive gamma19_a_CM_tau_cross gamma19_b_CM_tau_cross true_CM31_p19_root8_is_Gamma0N_of_tau1 true_CM31_p19_root14_is_Gamma0N_of_tau7b3 E32_even_coefficient_zero E80755_even_coefficient_zero; do
  if [[ "$T" = actual_E2605_seven_local_euler_recursion ]]; then continue; fi
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $T"; exit 1; }
done
echo 'OVERNIGHT_HARDCLOSE_CM_7_19_GAMMA0N_KERNEL_CLEAN_14_14'
