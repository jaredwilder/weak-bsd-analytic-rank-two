#!/usr/bin/env bash
set -eo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source /root/work/shared/weakbsd-solve-gpt/GPT6_H1_GZK_UNRESTRICTED_DIRECT_20261202_1857/ENV.sh
export LEAN_PATH="$REL:/root/work/shared/weakbsd-solve-gpt/BSD_ABSOLUTE_FROBENIUS_LOCAL_20261204:$LEAN_PATH"
lake env lean --root="$REL" "$@"
