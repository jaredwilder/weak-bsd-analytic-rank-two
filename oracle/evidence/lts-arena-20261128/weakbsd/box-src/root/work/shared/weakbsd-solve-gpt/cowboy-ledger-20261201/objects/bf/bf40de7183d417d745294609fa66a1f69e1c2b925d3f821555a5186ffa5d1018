#!/usr/bin/env bash
set -eu
D="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$F"
git rev-parse HEAD
lake env lean --version
lake env lean "$D/Step01.lean"
lake env lean "$D/PoleObstruction.lean"
set +e
lake env lean "$D/WholeTarget.lean"
status=$?
printf 'WholeTarget exit=%s\n' "$status"
exit "$status"
