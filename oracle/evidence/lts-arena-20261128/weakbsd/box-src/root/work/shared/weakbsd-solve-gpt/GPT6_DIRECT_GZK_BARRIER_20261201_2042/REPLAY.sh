#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
if test -f "$D/PEER_SHA256SUMS"; then
  (cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
fi
modules=(GaussTwistCore GaussTwistFinite GaussTwistInfinite ChiResidueKernel Actual2605Dirichlet Actual2605Primitive Actual2605Jacobi Actual2605Quadratic E2605ActualFourier E2605GaussNonzero E2605TrueHeatFromE32 E2605TrueCentralMomentE32 E2605TrueWeakBSDLowLevelIff E2605ActualEichlerLog)
for M in "${modules[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in \
 'primitive_twist_gauss_identity' \
 'primitive_twist_finite_qseries' \
 'primitive_twist_infinite_qseries' \
 'actual_twist_character_primitive' \
 'chi2605_eq_jacobi_all_integers' \
 'actual_twist_character_inverse_eq_self' \
 'actual_E2605_LFunction_coeff_is_quadratic_twist' \
 'actual_E2605_fourier_equals_Gauss_twisted_E32' \
 'actual_E2605_gauss_sum_ne_zero' \
 'actual_E2605_recovery_from_low_level_32' \
 'actual_E2605_BSD_heat_as_E32_Gauss_twist' \
 'actual_E2605_H1_exact_low_level_E32_integral' \
 'actual_E2605_H1_zero_iff_CM_E32_period_zero' \
 'E2605_weakBSD_iff_actual_low_level_X0_32_CM_period_zero' \
 'exactEichlerLog_summable' \
 'actual_E2605_Eichler_log_from_E32'; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AXIOM_AUDIT $T"; exit 1; }
done
echo 'E2605_TRUE_E32_CM_PERIOD_AND_EICHLER_LOG_BSD_IFF_KERNEL_PASS'
