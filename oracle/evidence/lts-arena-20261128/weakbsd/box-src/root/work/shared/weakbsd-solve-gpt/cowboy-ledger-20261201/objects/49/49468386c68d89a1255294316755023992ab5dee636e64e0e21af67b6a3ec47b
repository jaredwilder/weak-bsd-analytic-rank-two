#!/bin/bash
D=/root/work/shared/weakbsd-solve-gpt
F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
W=$D/campaign3-residue-inverse
export D F W
cd "$F"
for n in 01 08 15 22 29; do
  timeout 110 lake env bash -c 'export LEAN_PATH="$F/.lake/build/lib/lean:$D:$D/campaign2:$D/fearless-round3-build:$D/fearless-campaign-build:$W:$LEAN_PATH"; lean -j2 "$W/rounds/Batch$1.lean"' _ "$n" > "$W/rounds/Batch$n.log" 2>&1
  rc=$?
  echo "$rc" > "$W/rounds/Batch$n.exit"
  echo "Batch$n exit=$rc"
done
