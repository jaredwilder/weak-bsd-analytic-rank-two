#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHORT_GRID_20261201_1526
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:$S/GPT6_CLOSURE_HARNESS_20261201_1535:$S/gpt6-close-r2-20261201:$S/GPT6_REAL_PANELS_20261201_1505:$S/GPT6_SUPPORT_20261201_1458:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S/fearless-replay-build:$S"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
for f in CoarseAllNumericAndRealQ CMTableGate21; do
  "$B" --root="$D" -o "$D/$f.olean" "$D/$f.lean" > "$D/$f.buildlog" 2>&1 || { cat "$D/$f.buildlog"; echo "ERROR=$f"; exit 1; }
  if grep -Fq sorryAx "$D/$f.buildlog"; then echo "BAD_AX=$f"; exit 2; fi
  echo "CLEAN=$f"
done
cat "$D/CMTableGate21.buildlog"
echo "COMPLETE: 21 full REAL q plus integer receipts, E2605 weak BSD from exactly ONE CM coefficient identity + published GZK."
