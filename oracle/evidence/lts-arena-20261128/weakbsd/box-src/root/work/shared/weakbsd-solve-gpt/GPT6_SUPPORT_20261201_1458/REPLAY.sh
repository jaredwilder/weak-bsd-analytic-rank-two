#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
for M in E2605FourSupport E2605BadPrimeSupport E2605SignedSupport SupportRelease; do
  export MODULE="$M"
  lake env bash -c 'set -e; D=/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458; export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405:/root/work/shared/weakbsd-solve-gpt/GPT6_SUPPORT_20261201_1458:/root/work/shared/weakbsd-solve-gpt/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201"; lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$MODULE.olean" "$D/$MODULE.lean"' > "$D/$M.replay.log" 2>&1
  if grep -Eq "sorryAx|error:" "$D/$M.replay.log"; then cat "$D/$M.replay.log"; exit 1; fi
  echo "PASS $M"
done
echo KERNEL_CLEAN_TRUE_E2605_FOURIER_SUPPORT
