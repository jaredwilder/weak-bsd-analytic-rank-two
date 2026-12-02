#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHORT_GRID_20261201_1526
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export D
export LEAN_PATH="$D:$S/GPT6_CLOSURE_HARNESS_20261201_1535:$S/gpt6-close-r2-20261201:$S/GPT6_REAL_PANELS_20261201_1505:$S/GPT6_SUPPORT_20261201_1458:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S/fearless-replay-build:$S"
export B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
seq -w 0 20 | xargs -P 8 -I {} bash -c '
  "$B" --root="$D" -o "$D/CoarseQReal_{}.olean" "$D/CoarseQReal_{}.lean" > "$D/CoarseQReal_{}.log" 2>&1 ||
    { echo "ERROR REAL_Q {}"; tail -40 "$D/CoarseQReal_{}.log"; exit 1; }
  if grep -Fq sorryAx "$D/CoarseQReal_{}.log"; then echo "BAD_AX REAL_Q {}"; exit 1; fi
  echo "CLEAN ACTUAL_REAL_Q_COARSE_PAIR {}"
'
test "$(grep -l 'depends on axioms: \[propext' "$D"/CoarseQReal_??.log | wc -l)" -eq 21
(cd "$D"; sha256sum CoarseQReal_??.lean BUILD_COARSE_Q21.sh GEN_COARSE_Q_21.py > QREAL_SHA256SUMS)
echo "KERNEL_CLEAN ORIGINAL_21_TRUE_REAL_Q_PAIRS=21/21 TRUE_EXP_ENDPOINTS=42"
