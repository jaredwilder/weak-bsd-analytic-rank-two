#!/bin/bash
D=/root/work/shared/weakbsd-solve-gpt
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
set -o pipefail
export MODULE="$1"
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-campaign-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt/fearless-round3-replay:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt/campaign3-residue-inverse:/root/work/shared/weakbsd-solve-gpt/campaign2:/root/work/shared/weakbsd-solve-gpt"; D=/root/work/shared/weakbsd-solve-gpt; lean --root="$D" -o "$D/fearless-jet-build/$MODULE.olean" "$D/$MODULE.lean"' 2>&1 | tee "$D/$1.log"
