#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT="$S/GPT6_DIRECT_HEIGHT_GROUPLAW_REPAIR_20261202_1912"
source "$S/CROSS_CLOSE_MORNING_20261202/NUMENV.sh"
test "$(git -C "$BSD_REPO" rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$S";sha256sum -c "$TGT/PEER_SHA256SUMS") > "$TGT/PEER_SHA256_CHECK.log" 2>&1 || { cat "$TGT/PEER_SHA256_CHECK.log";exit 1; }
export LEAN_PATH="$TGT:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/CROSS_CLOSE_ODD_PRIME_20261202:$S/GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622:$LEAN_PATH"
cd "$BSD_REPO"
M=ActualAddSubGroupLawFixed
lake env lean --root="$TGT" -o "$TGT/$M.olean" "$TGT/$M.lean" > "$TGT/$M.replay.log" 2>&1 || { tail -60 "$TGT/$M.replay.log";exit 1; }
if grep -Eq 'sorryAx|error:' "$TGT/$M.replay.log";then tail -60 "$TGT/$M.replay.log";exit 1;fi
for th in actual_short_point_sub_minus actual_short_secant_addX_plus actual_short_point_add_plus;do
 grep -Fq "$th' depends on axioms:" "$TGT/$M.replay.log" || { echo "FAIL_AXIOM_ENDPOINT:$th";exit 1;}
done
echo 'E2605_TRUE_ELLIPTIC_GROUP_PLUS_MINUS_CANONICAL_HEIGHT_BRIDGE_KERNEL_PASS'
