#!/usr/bin/env bash
set -e
S=/root/work/shared/weakbsd-solve-gpt
source "$S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010/ENV.sh"
D="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
R=/root/claude-solve/bridgefam
LP=$D:$S/GPT6_CAMPAIGN_20261130:$S/fearless-round3-build:$S/fearless-round3-replay:$S/GPT6_MIRACLE_CAMPAIGN_1830:/root/work/shared/weakbsd-solve-gpt/BSD_E34_CENTRAL_STRIKE_20261203:$R/olean:/root/claude-solve/hasse:/root/claude-solve/rankfam:/root/claude-solve/link41/olean:/root/claude-solve/fareylink/olean:$S:$S/GPT6_E34_LOCAL2_TRUE_REDUCTION_20261202_2038:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:/root/arena/solve/b41/olean:/root/arena/solve/c41/olean
export LP D
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$LP"; lean --root="$D" "$@"' -- "$@"
