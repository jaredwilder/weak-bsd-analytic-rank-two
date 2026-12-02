#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHORT_GRID_20261201_1526
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:$S/GPT6_REAL_PANELS_20261201_1505:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SUPPORT_20261201_1458:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S/fearless-replay-build:$S"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
"$B" --root="$D" -o "$D/CMGrid383.olean" "$D/CMGrid383.lean" > "$D/CMGrid383.buildlog" 2>&1
echo "CLEAN CMGrid383"
"$B" --root="$D" -o "$D/CM383SignedClose.olean" "$D/CM383SignedClose.lean" > "$D/CM383SignedClose.log" 2>&1 || { cat "$D/CM383SignedClose.log"; exit 1; }
cat "$D/CM383SignedClose.log"
echo "CLEAN CM383SignedClose"
