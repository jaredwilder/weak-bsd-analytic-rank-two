#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DEC2_CM31_INERT11_INTEGRAL_RING_FIELD_20261202_1730"
source "$S/GPT6_DEC2_SEED_SATURATION_20261202_1638/ENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641:$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221:$S/GPT6_HARDCLOSE_20261201_1655:$LEAN_PATH"
test "$(git -C "$R" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
mods=(TrueCM31Residue11 TrueCM31Principal11 TrueCM31LocalModel)
for M in "${mods[@]}"; do
  echo "START $M"
  lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay.log" 2>&1 || { echo "COMPILER_FAILED $M"; tail -100 "$TGT/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$TGT/$M.replay.log"; then echo "AXIOM_FAILED $M"; tail -100 "$TGT/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'omega11_quadratic' \
 'evalOrder31Hom_omega' \
 'evalOrder31Hom_surjective' \
 'inertPrime11_isMaximal' \
 'true_CM31_residue_ideal11_equiv_F121' \
 'eleven_mem_inertPrime11' \
 'true_CM31_inertPrime11_eq_principal11' \
 'true_CM31_integer_order_mod_11_ring_equiv_F121' \
 'true_E2605_order_prime11_reduction_identified_with_F121' \
 'true_E2605_order11_good_reduction' \
 'true_E2605_QUADRATIC_ORDER11_INERT_LOCAL_GEOMETRY_EULER'; do
  grep -Fq "$T' depends on axioms:" "$TGT"/*.replay.log || { echo "MISSING_THEOREM_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_CM31_TRUE_INTEGER_ORDER_MOD11_EQ_F121_LOCAL_ELLIPTIC_EULER_KERNEL_PASS'
