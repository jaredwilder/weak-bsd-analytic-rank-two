#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$P"
export PATH=/root/.elan/bin:$PATH
MODULES=(PanelLogBase SupportedRowCore PanelLogAll E2605SupportedBSDClose E2605FastCMConditionalClose E2605OneDimConditionalClose RealPanelRelease)
for M in "${MODULES[@]}"; do
  echo "START $M"
  export MODULE="$M"
  lake env bash -c 'set -e; D=/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505; export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405:/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458:/root/work/shared/weakbsd-solve-gpt/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_REAL_PANELS_20261201_1505:/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"' > "$D/$M.finalreplay.log" 2>&1 || { tail -60 "$D/$M.finalreplay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$M.finalreplay.log"; then cat "$D/$M.finalreplay.log"; exit 1; fi
  echo "CLEAN $M"
done
expected=78
actual="$(find "$D" -maxdepth 1 -name 'PanelLogBlock_*.olean' | wc -l)"
[[ "$actual" == "$expected" ]] || { echo "FAIL block count $actual != $expected"; exit 1; }
for b in $(seq 0 77); do M="PanelLogBlock_$(printf '%03d' "$b")"; [[ -s "$D/$M.olean" ]] || exit 1; if grep -Eq 'sorryAx|error:' "$D/$M.log"; then exit 1; fi; done
grep -q '^KERNEL_CLEAN_ALL_617_ORIGINAL_REAL_LOG_PANELS$' "$D/REPLAY_PARALLEL.full.log"
echo "ALL_78_BLOCKS_VERIFIED_AND_617_ROW_REAL_LOG_THEOREM_CLEAN"
echo "KERNEL_CLEAN_CONDITIONAL_E2605_SUPPORTED_FOURIER_CLOSURE"
