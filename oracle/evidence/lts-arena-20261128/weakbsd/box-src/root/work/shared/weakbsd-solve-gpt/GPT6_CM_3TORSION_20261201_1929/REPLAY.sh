#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CM_3TORSION_20261201_1929
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905:/root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SPLITTING_20261201_1914:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
for M in PrimeCube PrimeNonprincipal PrimeCRT2 Prime2RingCRT CMOrderDomain PrimeSquareNonprincipal PeerCMFusion FractionalClass3 ClassThreeOrbit ReducedFormsIdealOrbit CMClassRelease; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -50 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
# Fail-closed check all 10 integrated endpoints transitive axiom receipts.
for name in \
  primeTwo_cube_is_principal primeTwo_not_principal prime_two_factorization \
  splitModTwo cmNorm_eq_zero_iff_zero primeTwo_square_not_principal \
  peer_generator_ideal_eq_our_kernel_prime fractional_prime_isUnit \
  primeClass3_order_eq_three conjugateClass3_eq_square primeClass3_cyclic_subgroup_card primeClass3_three_orbit_equiv reducedCM31_form_ideal_dictionary CM31_integrated_class_three_theorem; do
  grep -Fq "$name' depends on axioms:" "$D/CMClassRelease.replay.log" || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
echo 'INTEGRATED_CM31_CLASSGROUP_ORDER_THREE_KERNEL_PASS'
