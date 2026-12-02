#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_H1_HEEGNER_TRACE_STRIKE_20261201_2238"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_CM_3TORSION_20261201_1929:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_HEEGNER_SPLITTING_20261201_1914:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
# Verify source parity with every source that this proof chain imports.
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
# Revalidate the PRIOR fully audited E2605 raw character/period release.
(cd "$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042"; sha256sum -c SHA256SUMS) > "$D/PREV_RELEASE_SHA256_CHECK.log" 2>&1 || { cat "$D/PREV_RELEASE_SHA256_CHECK.log"; exit 1; }
modules=(
 ShiftToUpperHalfPlane
 Gauss2605Square
 GenuineCM31LevelTrace
 CMModularMatrix
 Hecke7CMRelations
 Hecke7LocalEuler
 Hecke7AllCoefficients
 Hecke7RootOrthogonality
 Hecke7TsumReindex
 Hecke7InfiniteSeries
 Hecke7ActualLogCoeff
 Hecke7ActualFullLog
 Hecke7ActualUpperHalf
 Hecke7TrueHeegnerTrace
 Prime7ClassThreeArithmetic
 Prime7ClassThreeGroup
 Prime7Maximal
)
for M in "${modules[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:|declaration uses `sorry`|axioms:.*\b[Aa]xiom\b' "$D/$M.replay.log"; then
     echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1
  fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'E2605_qlog_from_CM_level32' \
 'actual_E2605_gauss_sum_square' \
 'exact_genuine_Heegner_CM31_trace_via_level32' \
 'actual_CM31_tau_is_SL2_mobius' \
 'actual_E2605_CM31_pair_are_seven_Hecke_neighbors' \
 'actual_E2605_seven_local_euler_recursion' \
 'actual_E2605_full_Hecke7_coefficient_recursion' \
 'hecke7_exact_roots_filter' \
 'tsum_divisor_filter_reindex' \
 'exact_hecke7_full_infinite_qseries' \
 'true_E2605_log_coeff_seven_recursion' \
 'actual_E2605_Hecke7_logarithm_qseries' \
 'actual_E2605_Hecke7_qlog_geometric' \
 'actual_E2605_CM31_Hecke7_horizontal_vertical_trace' \
 'actual_CM31_prime2_times_prime7_is_principal' \
 'actual_CM31_prime7_class_eq_order3_square' \
 'actual_CM31_prime7_is_maximal'; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_KERNEL_AUDIT $T"; exit 1; }
done
echo 'E2605_TRUE_HECKE7_HEEGNER_CM31_CLASSGROUP_KERNEL_PASS_17_MODULES'
