#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_GEOMETRIC_DIRECT_STRIKE_20261201_2240"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
export LEAN_PATH="$D:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_CAMPAIGN_20261130:$S/GPT6_MIRACLE_CAMPAIGN_1830:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S:$LEAN_PATH"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$D"; sha256sum -c SHA256SUMS)
modules=(GaussSquareComposite ActualGauss2605 ExactGaussPeriod RawCMPeriod RawMomentSquare GaussNoShortcut)
for M in "${modules[@]}"; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILER $M"; tail -65 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in primitive_even_quadratic_gauss_square actual_character_even actual_E2605_gauss_sum_square actual_gauss_inverse_exact actual_E2605_twisted_fourier_normalized actual_E2605_first_moment_as_raw_E32_period actual_E2605_weakBSD_iff_raw_E32_twisted_period_zero actual_E2605_first_moment_square_eq_raw_period_square_div_2605 character_projector_of_linear_q character_projector_not_identically_zero; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "FAIL_MISSING_AUDIT $T"; exit 1; }
done
echo 'NEW_COMPOSITE_GAUSS_AND_RAW_TRUE_E2605_BSD_PERIOD_SQUARE_KERNEL_PASS'
