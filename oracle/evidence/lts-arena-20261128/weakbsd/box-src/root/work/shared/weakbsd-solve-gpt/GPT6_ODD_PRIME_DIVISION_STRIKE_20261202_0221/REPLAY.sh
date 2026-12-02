#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
# The explicit dependency resolver already found the REAL .olean roots in
# /root/arena/solve and peer GPT-BOX directories. This file is pinned and
# itself SHA checked; replay never fabricates missing .olean dependencies.
test -s "$D/POINT_SUCCESS_LEAN_PATH"
export LEAN_PATH="$D:$S/GPT6_KERNEL_WALL_STRIKE_20261202_0221:$(cat "$D/POINT_SUCCESS_LEAN_PATH")"
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
cd "$BSD_REPO"
mods=(TriplePolynomial TripleCoordinateIdentity TriplePointFormula TripleSurjectivity ActualE2605ThreeDescent E2605TrueOddKummer KolyvaginPrime11And23 GenericThreeCompatibleInertEuler GenericThreeCompatibleFullHecke GenericThreeCompatibleLogHecke KolyvaginHecke11And23Log KolyvaginUpperHalf11And23 KolyvaginPoint11And23 CM31Kolyvagin11And23Trace InfiniteTrueHeegnerPointNorm)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -65 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'exists_ninth_degree_geometric_division_candidate' \
 'tripleNumerator_coeff_nine' \
 'bezout_division_polynomial' \
 'tripledX_true_division_polynomial' \
 'true_three_point_from_polynomial' \
 'congruent_algclosed_tripling' \
 'actual_E2605_geometric_tripling' \
 'actual_E2605_rational_fixed_tripling' \
 'actual_E2605_H1_zero_of_three_Euler_descent' \
 'actual_E2605_weakBSD_of_three_Euler_descent' \
 'actual_E2605_three_Kummer_injective' \
 'actual_E2605_odd_Kummer_27_lower' \
 'actual_E2605_three_cohomology_hard_contradiction' \
 'actual_Kolyvagin_auxiliary_prime11' \
 'actual_Kolyvagin_auxiliary_prime23' \
 'actual_two_distinct_Kolyvagin_auxiliary_primes' \
 'true_E2605_inert_local_euler_recursion' \
 'true_E2605_all_inert_prime_Hecke_recursion' \
 'true_E2605_all_inert_log_coeff_recursion' \
 'true_E2605_Kolyvagin11_qlog' \
 'true_E2605_Kolyvagin23_qlog' \
 'true_E2605_all_inert_Hecke_qlog_geometric' \
 'true_E2605_Kolyvagin11_qlog_geometric' \
 'true_E2605_Kolyvagin23_qlog_geometric' \
 'actual_E2605_Kolyvagin11_point_group' \
 'actual_E2605_Kolyvagin23_point_group' \
 'actual_CM31_three_Heegner_Kolyvagin11_point_trace' \
 'actual_CM31_three_Heegner_Kolyvagin23_point_trace' \
 'true_CM31_all_inert_Heegner_point_group_norm' \
 'true_E2605_p3_Kolyvagin_infinite_class_point_local_package'; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_ODD_PRIME_THREE_TRUE_HEEGNER_INFINITE_CLASS_GROUP_HECkE_KERNEL_PASS'
