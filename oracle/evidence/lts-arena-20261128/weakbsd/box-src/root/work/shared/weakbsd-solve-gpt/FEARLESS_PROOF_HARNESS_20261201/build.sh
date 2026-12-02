#!/bin/bash
D=/root/work/shared/weakbsd-solve-gpt
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
set -o pipefail
export MODULE="$1"
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-campaign-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-replay:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt/GPT6_SIGNED_GRID_BRIDGE_20261201_1500:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_STRIKE_20261201_133x:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320:/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_HORNER_20261201_1405:/root/work/shared/weakbsd-solve-gpt/FEARLESS_PROOF_HARNESS_20261201:/root/work/shared/weakbsd-solve-gpt"; D=/root/work/shared/weakbsd-solve-gpt/FEARLESS_PROOF_HARNESS_20261201; lean --root="$D" -o "$D/$MODULE.olean" "$D/$MODULE.lean"' 2>&1 | tee "$D/FEARLESS_PROOF_HARNESS_20261201/$1.log"
