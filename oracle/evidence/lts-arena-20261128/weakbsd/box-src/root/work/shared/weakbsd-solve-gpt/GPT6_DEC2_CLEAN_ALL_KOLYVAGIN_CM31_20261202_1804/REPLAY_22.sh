#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DEC2_CLEAN_ALL_KOLYVAGIN_CM31_20261202_1804"
source "$S/CROSS_CLOSE_MORNING_20261202/NUMENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$TGT";sha256sum -c SHA256SUMS) > "$TGT/PARENT21_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PARENT21_SHA256_CHECK.log"; exit 1; }
(cd "$S";sha256sum -c "$TGT/PEER22_SHA256SUMS") > "$TGT/PEER22_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER22_SHA256_CHECK.log"; exit 1; }
export LEAN_PATH="$TGT:$S/GPT6_DEC2_ALL_INERT_CM31_RESIDUES_20261202_1741:$S/GPT6_DEC2_CM31_INERT11_INTEGRAL_RING_FIELD_20261202_1730:$S/GPT6_DEC2_TRUE_INERT_11_RESIDUE_FIELD_20261202_1711:$S/GPT6_GZK_FULLSTRIKE_20261201_1905:$S/GPT6_CM31_REAL_EULER_FACTOR_20261202_1641:$S/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622:$LEAN_PATH"
cd "$BSD_REPO"
M=TrueCM31CompletedElevenFieldEquivF121
lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay22.log" 2>&1 || { tail -60 "$TGT/$M.replay22.log";exit 1; }
if grep -Eq 'sorryAx|error:' "$TGT/$M.replay22.log"; then tail -60 "$TGT/$M.replay22.log";exit 1; fi
for th in evalC11_surjective evalC11_injective true_CM31_COMPLETED_LOCAL_11_FIELD_HAS_CARD121_AND_EGROUP144;do
  grep -Fq "$th' depends on axioms:" "$TGT/$M.replay22.log" || { echo "FAIL_AXIOM_ENDPOINT:$th";exit 1; }
done
echo 'E2605_TRUE_K31_COMPLETION_P11_EXACT_F121_FIELD_AND_INDEPENDENT_144_POINTCOUNT_KERNEL_PASS'
