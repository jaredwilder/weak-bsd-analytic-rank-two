#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_AUX80755_POSITIVE_KERNEL_20261202_0130"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$S/GPT62_HARDWALL_AUX_TWIST_20261201:$S/GPT6_E32_PERIOD_BRIDGE_20261201_2103:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_MOMENT1_20261201_1745:$LEAN_PATH:$BASE:$S/GPT6_MIRACLE_CAMPAIGN_1830"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
lake env lean --version
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS") > "$D/PEER_SHA256_CHECK.log" 2>&1 || { cat "$D/PEER_SHA256_CHECK.log"; exit 1; }
modules=(GeometricQuadraticTail UniversalCentralPositiveTail FiniteDominanceCloseGate Actual80755FiniteRankZeroGate PiMachinRational ExactExpAlternating Auxiliary80755CertifiedC Auxiliary80755CertifiedQ RationalCertificateTransfer ActualRankZeroRationalCertificate)
for M in "${modules[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in weighted_geometric_tail_exact coefficient_central_series_tail_le_geometric exact_analytic_central_value_pos_of_finite_cert actual_E80755_rank_zero_of_finite_kernel_certificate pi_15_digits_exact exp_neg_poly_10_9_bounds true_aux80755_C_strict_rational_enclosure true_aux80755_q_30_digit_rational_interval weighted_tail_le_of_q_le lowerFiniteTerm_le_true actual_E80755_pos_of_rational_finite_certificate actual_E80755_analytic_rank_zero_of_rational_finite_proof; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "MISSING_AUDIT $T"; exit 1; }
done
echo 'E80755_TRUE_RATIONAL_CERTIFICATE_TO_ANALYTIC_RANK_ZERO_KERNEL_PASS_FINITE_GATE_OPEN'
