#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SCALE_20261201_2010
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="$D:/root/work/shared/weakbsd-solve-gpt/GPT6_CM_3TORSION_20261201_1929:/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905:/root/work/shared/weakbsd-solve-gpt/GPT6_HEEGNER_SPLITTING_20261201_1914:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
if test -f "$D/PEER_SHA256SUMS"; then
  (cd /root/work/shared/weakbsd-solve-gpt; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
fi
for M in HeegnerScaleCore HeegnerThreeScalings HeegnerLevelClassGroup LevelHeegnerExactNonprincipal LevelHeegnerLocalOrientation E2605HeegnerArithmeticRelease; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -50 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for name in 'span_pair_mul_singleton' 'ideal_pair_unimodular' 'actual_CM_ideal_scaling'; do
  grep -Fq "$name' depends on axioms:" "$D/HeegnerScaleCore.replay.log" || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
for name in 'levelIdeal0_principal_scaled' 'levelIdeal1_conjugate_prime_scaled' 'levelIdeal2_prime_scaled'; do
  grep -Fq "$name' depends on axioms:" "$D/HeegnerThreeScalings.replay.log" || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
for name in 'actual_conductor_three_classes' 'levelIdeal1_not_principal' 'levelIdeal2_not_principal' 'all_three_conjugate_into_minus' 'full_actual_E2605_conductor_heegner_arithmetic_bridge'; do
  grep -Fq "$name' depends on axioms:" "$D/${M}.replay.log" && continue || true
  grep -Fq "$name' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $name"; exit 1; }
done
echo 'E2605_TRUE_LEVEL_HEEGNER_THREE_CLASSGROUP_KERNEL_PASS'
