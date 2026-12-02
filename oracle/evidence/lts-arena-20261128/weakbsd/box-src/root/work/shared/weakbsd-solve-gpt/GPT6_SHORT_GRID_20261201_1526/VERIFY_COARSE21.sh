#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_SHORT_GRID_20261201_1526
cd "$D"
for i in $(seq -w 0 20); do
  test -s "CoarseHorner_${i}.log"
  test -s "CoarseHorner_${i}.olean"
  test "$(grep -c 'depends on axioms: \[propext\]' "CoarseHorner_${i}.log")" -eq 2
  if grep -Fq sorryAx "CoarseHorner_${i}.log"; then echo "BAD_AX=$i"; exit 1; fi
  echo "VERIFIED COARSE_SIGNED_NUMERIC=$i POS+NEG two kernel-clean integer results"
done
test "$(grep -c 'CLEAN COARSE_NUMERIC_' COARSE21.replay.log)" -eq 21
sha256sum CMHornerData.lean CoarseHorner_??.lean BUILD_COARSE21.sh GEN_COARSE_21.py > COARSE_SHA256SUMS
sha256sum -c COARSE_SHA256SUMS
echo "KERNEL_CLEAN ORIGINAL_SIGNED_COARSE_NUMERIC=21/21 POS_AND_NEG_EQUALITIES=42 NoSorryAx=YES"
