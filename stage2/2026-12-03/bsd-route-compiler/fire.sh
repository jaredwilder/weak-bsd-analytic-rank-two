#!/usr/bin/env bash
set -eo pipefail
D=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
S=/root/work/shared/weakbsd-solve-gpt
source "$S/GPT62_GALOIS_FROB_CLOSE_20261202/ENV.sh"
D=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
R=/root/claude-solve/bridgefam
LP=$D:$R/olean:/root/claude-solve/hasse:/root/claude-solve/rankfam:/root/claude-solve/link41/olean:/root/claude-solve/fareylink/olean:$S:/root/arena/solve/e13kern/olean:/root/arena/solve/headn/olean:/root/arena/solve/close2937/olean:/root/arena/solve/b41/olean:/root/arena/solve/c41/olean:$S/FULL_BSD_DIAGONAL_HEIGHT_20261202_1922:$S/FULL_BSD_NERON_TATE_NORTHCOTT_20261202_1937:$S/FULL_BSD_DIRECT_GZK_STRIKE_20261202_1855:$S/FULL_BSD_NERON_TATE_20261202_1928
export LP D
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
lake env bash -c 'export LEAN_PATH="$LEAN_PATH:$LP"; lean --root="$D" "$@"' -- "$@"
