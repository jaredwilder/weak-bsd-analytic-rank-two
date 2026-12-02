#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
export PATH=/root/.elan/bin:$PATH
export D P
export LEAN_EXTRA='/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405:/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458:/root/work/shared/weakbsd-solve-gpt/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505'
for b in $(seq 0 77); do printf '%03d\n' "$b"; done | xargs -P 8 -I '{}' bash -c '
 set -euo pipefail
 M="PanelLogBlock_$1"
 if [[ -s "$D/$M.olean" ]]; then echo "CLEAN_ALREADY $M"; exit 0; fi
 export MODULE="$M"
 if ! lake env bash -c '\''set -e; export LEAN_PATH="$LEAN_PATH:$LEAN_EXTRA"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"'\'' > "$D/$M.log" 2>&1; then
   echo "FAIL $M"; tail -30 "$D/$M.log"; exit 1
 fi
 if grep -Eq "sorryAx|error:" "$D/$M.log"; then echo "FAIL_AX $M"; exit 1; fi
 echo "CLEAN $M"
' _ '{}'
echo 'START PanelLogAll'
export MODULE=PanelLogAll
lake env bash -c 'set -e; export LEAN_PATH="$LEAN_PATH:$LEAN_EXTRA"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"' > "$D/PanelLogAll.log" 2>&1 || { tail -50 "$D/PanelLogAll.log"; exit 1; }
if grep -Eq 'sorryAx|error:' "$D/PanelLogAll.log"; then tail -40 "$D/PanelLogAll.log"; exit 1; fi
echo 'KERNEL_CLEAN_ALL_617_ORIGINAL_REAL_LOG_PANELS'
