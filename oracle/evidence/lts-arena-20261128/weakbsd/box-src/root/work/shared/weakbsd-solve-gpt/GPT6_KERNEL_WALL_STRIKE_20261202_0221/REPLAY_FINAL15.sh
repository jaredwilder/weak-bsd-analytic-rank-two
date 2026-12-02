#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D="$S/GPT6_KERNEL_WALL_STRIKE_20261202_0221"
P="$S/GPT6_AUX80755_POSITIVE_KERNEL_20261202_0130"
O="$S/GPT6_OVERNIGHT_HARDCLOSE_20261202_0127"
source "$S/GPT6_BSD_HARNESS_20261201_1555/ENV.sh"
BASE=$(cat "$S/GPT6_HASSE_DISK_20261201_2004/SUCCESS_LEAN_PATH")
export LEAN_PATH="$D:$P:$O:$S/GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221:$S/CROSS_CLOSE_DESCENT_20261202:$S/GPT6_CAMPAIGN_20261130:$S/fearless-round3-build:$S/fearless-build:$S/fearless-campaign-build:$S/GPT62_HARDWALL_AUX_TWIST_20261201:$S/GPT6_E32_PERIOD_BRIDGE_20261201_2103:$S/GPT6_DIRECT_GZK_BARRIER_20261201_2042:$S/GPT6_HARDCLOSE_20261201_1655:$S/GPT6_MOMENT1_20261201_1745:$LEAN_PATH:$BASE:$S/GPT6_MIRACLE_CAMPAIGN_1830"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$D" && sha256sum -c SHA256SUMS)
(cd "$S" && sha256sum -c "$D/PEER_SHA256SUMS" && sha256sum -c "$D/KOLY_PEER_SHA256SUMS")
cd "$BSD_REPO"
for M in FixedPointPower FixedPointSigned OnePassCertifiedLedger KernelIntegerCriterion ActualRankZeroIntegerGate Actual875KernelCriterion OddTSumFixed OddLinearTail KernelOddIntegerCriterion Actual802OddRankZero Exact802KernelGoal InfiniteTrueKolyvagin3 InfiniteTrueKolyvaginLocalGroup FastTailRecursiveLedger InfiniteTrueKolyvaginLocalTorsion; do
  echo "START $M"
  lake env lean --root="$D" -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.replay.log" 2>&1 || { echo "FAIL_COMPILE $M"; tail -50 "$D/$M.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.replay.log"; then echo "FAIL_AXIOM $M"; tail -50 "$D/$M.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $M"
done
for T in lower_sound upper_sound signed_floor_sound signedTerm_sound signedFinitePrefix_sound ledger_exact_invariant ledger_onepass_is_rigorous_lower_bound integer_linear_tail_domination true_aux_finite_lower_of_onepass actual_E80755_rank_zero_of_ONE_integer_ledger_check fast875Coeff_matches_TRUE_HasseWeil TRUE_aux_E80755_rankzero_iff_FINITE_CHECK_sufficient exact_odd_support_tsum_reindex exact_odd_linear_weighted_central_tail_bound integer_odd_tail_domination odd_tail_mono actual_E80755_a_odd_index_zero true_aux_E80755_rankzero_of_ONE_802k_integer_check fast802Coeff_TRUE actual_E80755_rankzero_FROM_802k_NUMERIC_LEAN_GOAL true_kolyvagin_congruences true_inert31_for_progression every_prime_11_mod_372_is_true_Kolyvagin3_candidate infinitely_many_TRUE_E2605_Kolyvagin3_primes always_larger_TRUE_E2605_Kolyvagin3_prime true_kolyvagin_prime_away_from_conductor true_E2605_good_reduction_at_Kolyvagin3_prime true_E2605_local_Fp_group_order true_E2605_local_group_card_divisible_three ledgerTailGo_eq_ledger ledgerFast_eq ledgerFast_true_lower_bound true_E2605_local_reduced_curve_isElliptic true_E2605_local_Fp_three_torsion; do
  grep -Fq "$T' depends on axioms:" "$D"/*.replay.log || { echo "MISSING_AUDIT $T"; exit 1; }
done
echo 'E2605_INFINITE_TRUE_KOLYVAGIN_LOCAL_ORDER_AND_E80755_FAST_INTEGER_BRIDGE_15_MODULE_KERNEL_CLEAN__H1_AND_NUMERIC_WITNESS_OPEN'
