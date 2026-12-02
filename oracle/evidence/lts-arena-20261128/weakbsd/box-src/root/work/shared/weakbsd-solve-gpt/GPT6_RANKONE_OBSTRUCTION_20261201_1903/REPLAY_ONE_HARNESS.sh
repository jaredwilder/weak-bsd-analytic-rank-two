#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_RANKONE_OBSTRUCTION_20261201_1903
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh
export LEAN_PATH="/root/work/shared/weakbsd-solve-gpt/FEARLESS_PROOF_HARNESS_20261201:/root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130:/root/work/shared/weakbsd-solve-gpt/fearless-round3-build:/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655:$D:$LEAN_PATH"
lake env lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/RankOneGateHarness.olean" "$D/RankOneGateHarness.lean"
