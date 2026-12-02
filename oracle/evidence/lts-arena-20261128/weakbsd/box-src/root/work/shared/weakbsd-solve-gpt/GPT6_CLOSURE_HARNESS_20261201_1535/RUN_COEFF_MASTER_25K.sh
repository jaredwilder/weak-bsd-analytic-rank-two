#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
export D
for i in 00 01 02 03; do
  while [[ ! -s "$D/CoeffGroupsAgg_${i}.olean" ]]; do
    sleep 8
  done
done
"$D/env.sh" bash -c '
 set -euo pipefail
 export D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
 M=CoeffMasterCore25K
 lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.log" 2>&1 || { tail -100 "$D/$M.log"; exit 1; }
 if grep -Eq "sorryAx|error:" "$D/$M.log"; then tail -80 "$D/$M.log"; exit 1; fi
 echo "VERIFIED $M"
 for M in CoeffMasterIndex25K CoeffMasterPos25K CoeffMasterNeg25K; do echo "$M"; done | xargs -P 3 -I "{}" bash -c '\''
  set -euo pipefail
  M="$1"
  lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.log" 2>&1 || { echo "FAIL_COMPILE $M"; tail -90 "$D/$M.log"; exit 1; }
  if grep -Eq "sorryAx|error:" "$D/$M.log"; then echo "FAIL_AX $M"; exit 1; fi
  echo "VERIFIED $M"
 '\'' _ "{}"
 M=CoeffMasterAll25K
 lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$M.olean" "$D/$M.lean" > "$D/$M.log" 2>&1 || { tail -100 "$D/$M.log"; exit 1; }
 if grep -Eq "sorryAx|error:" "$D/$M.log"; then tail -80 "$D/$M.log"; exit 1; fi
 echo "VERIFIED $M"
' | tee "$D/COEFF_MASTER_25K_REPLAY.full.log"
echo "ENTIRE_4991_ORIGINAL_COEFFICIENT_LIST_INDEX_AND_HORNER_DATA_KERNEL_VERIFIED"
