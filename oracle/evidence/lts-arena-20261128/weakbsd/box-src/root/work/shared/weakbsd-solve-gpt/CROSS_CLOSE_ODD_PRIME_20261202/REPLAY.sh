#!/usr/bin/env bash
set -eo pipefail
N="$(cd "$(dirname "$0")" && pwd)"
cd "$N"
sha256sum -c SHA256.sources
(cd ../CROSS_CLOSE_DESCENT_20261202 && sha256sum -c SHA256.sources)
source "$N/ENV.sh"
export N
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
start=$(date +%s)
lake env bash "$N/REPLAY_INNER.sh"
echo "FULL_REPLAY_SECONDS=$(( $(date +%s)-start ))"
