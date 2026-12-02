#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DEC2_DIRECT_K31_RANK_CONTRADICTION_20261202_1707"
source "$S/GPT6_DEC2_SEED_SATURATION_20261202_1638/ENV.sh"
export LEAN_PATH="$TGT:$S/GPT6_HARDCLOSE_20261201_1655:$LEAN_PATH"
test "$(git -C "$R" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log"; exit 1; }
lake env lean --root="$TGT" -o "$TGT/ActualK31RankAtLeastThree.olean" "$TGT/ActualK31RankAtLeastThree.lean" > "$TGT/ActualK31RankAtLeastThree.replay.log" 2>&1 || { tail -100 "$TGT/ActualK31RankAtLeastThree.replay.log"; exit 1; }
! grep -Eq 'sorryAx|error:' "$TGT/ActualK31RankAtLeastThree.replay.log"
for th in true_E2605_K31_MordellWeil_rank_ge_three true_E2605_K31_rank3_with_actual_E80755_central_nonvanishing; do
  grep -Fq "$th' depends on axioms:" "$TGT/ActualK31RankAtLeastThree.replay.log"
done
echo 'E2605_ACTUAL_K31_MW_RANK_GE_THREE_GENUINE_KERNEL_PASS'
