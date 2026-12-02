#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHORT_GRID_20261201_1526
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export D
export LEAN_PATH="$D:$S/GPT6_CLOSURE_HARNESS_20261201_1535:$S/GPT6_REAL_PANELS_20261201_1505:$S/GPT6_SUPPORT_20261201_1458:$S/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510:$S/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:$S/gpt6-close-r2-20261201:$S/GPT6_KERNEL_STRIKE_20261201_133x:$S/GPT6_HORNER_20261201_1405:$S/GPT6_CLOSE_20261201_1312:$S/GPT6_AUDIT_20261201_1320:$S/GPT6_CAMPAIGN_20261130:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-jet-build:$S/fearless-build:$S/fearless-campaign-build:$S/fearless-round3-build:$S/fearless-replay-build:$S"
export B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
echo "START $(date -u) PROJECT=$(cd "$P" && git rev-parse HEAD)"
"$B" --root="$D" -o "$D/CMHornerData.olean" "$D/CMHornerData.lean" > "$D/CMHornerData.log" 2>&1 || { cat "$D/CMHornerData.log"; exit 1; }
echo "CLEAN DATA IMPORT (these source weights still need coefficient identity check)"
seq -w 0 20 | xargs -P 8 -I {} bash -c '
  "$B" --root="$D" -o "$D/CoarseHorner_{}.olean" "$D/CoarseHorner_{}.lean" > "$D/CoarseHorner_{}.log" 2>&1 ||
    { echo "ERROR RECEIPT {}"; tail -60 "$D/CoarseHorner_{}.log"; exit 1; }
  if grep -Fq sorryAx "$D/CoarseHorner_{}.log"; then echo "BAD_AX {}"; exit 1; fi
  echo "CLEAN COARSE_NUMERIC_{} 2 INTEGER HORNER EQUALITIES"
'
for f in "$D"/CoarseHorner_??.log; do
  test -s "$f"
done
test "$(grep -l 'depends on axioms: \[propext\]' "$D"/CoarseHorner_??.log | wc -l)" -eq 21
echo "KERNEL_CLEAN ORIGINAL_SIGNED_COARSE_NUMERIC 21/21 POS_AND_NEG_EQUALITIES 42"
(cd "$D"; sha256sum CMHornerData.lean CoarseHorner_??.lean BUILD_COARSE21.sh GEN_COARSE_21.py > COARSE_SHA256SUMS)
echo "DONE $(date -u)"
