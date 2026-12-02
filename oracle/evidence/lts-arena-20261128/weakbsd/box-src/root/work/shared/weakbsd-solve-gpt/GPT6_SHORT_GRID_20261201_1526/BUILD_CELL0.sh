#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/GPT6_SHORT_GRID_20261201_1526
P=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BASE="$(cd "$P" && lake env printenv LEAN_PATH)"
export LEAN_PATH="$D:$S/GPT6_HORNER_20261201_1405:/root/arena/solve/e13kern/olean:$BASE:$S/fearless-build:$S/fearless-jet-build:$S"
B=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
"$B" --root="$D" -o "$D/FirstCellHorner.olean" "$D/FirstCellHorner.lean" > "$D/FirstCellHorner.log" 2>&1 || { cat "$D/FirstCellHorner.log"; exit 1; }
cat "$D/FirstCellHorner.log"
echo "CLEAN FIRST COMPLETE 9033 NONZERO ORIGINAL SIGNED HORNER INTEGERS"
