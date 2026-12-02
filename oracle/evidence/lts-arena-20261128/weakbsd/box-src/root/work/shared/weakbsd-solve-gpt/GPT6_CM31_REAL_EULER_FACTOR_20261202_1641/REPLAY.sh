#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641"
source "$S/CROSS_CLOSE_MORNING_20261202/NUMENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622:$S/GPT6_HARDCLOSE_20261201_1655:$LEAN_PATH"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
cd "$BSD_REPO"
lake env lean --root="$TGT" -o "$TGT/ActualLocalQuadraticFactor.olean" "$TGT/ActualLocalQuadraticFactor.lean" > "$TGT/ActualLocalQuadraticFactor.replay.log" 2>&1 || { tail -65 "$TGT/ActualLocalQuadraticFactor.replay.log"; exit 1; }
if grep -Eq 'sorryAx|error:' "$TGT/ActualLocalQuadraticFactor.replay.log"; then tail -65 "$TGT/ActualLocalQuadraticFactor.replay.log"; exit 1; fi
for th in 'true_E80755_local_prime_trace_twist' 'actual_inert_Euler_factor_symbolic' 'actual_split_Euler_factor_symbolic' 'true_E2605_E80755_inert_quadratic_Euler' 'true_E2605_E80755_split_quadratic_Euler' 'true_E2605_E80755_all_unramified_quadratic_Euler' 'true_E80755_twist_31_prime_trace_zero'; do
  grep -Fq "$th' depends on axioms:" "$TGT/ActualLocalQuadraticFactor.replay.log" || { echo "MISSING_AXIOM_AUDIT $th"; exit 1; }
done
echo 'E2605_E80755_CM31_ACTUAL_GOOD_LOCAL_EULER_POLYNOMIAL_KERNEL_PASS'
