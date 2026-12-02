#!/bin/bash
set -euo pipefail
W=/root/work/shared/weakbsd-solve-gpt/cowboy-ledger-20261201
cd "$W"
mkdir -p build replay
for m in SymSquare SymEuler ZetaHalf SquareSplit ZetaPrime PrimeOnlyClose GoodCofinite TateActual; do
  ./runlean.sh -o "$W/build/$m.olean" "$W/$m.lean" > "$W/replay/$m.log" 2>&1
  if grep -E "depends on axioms:.*sorryAx" "$W/replay/$m.log"; then exit 1; fi
done
