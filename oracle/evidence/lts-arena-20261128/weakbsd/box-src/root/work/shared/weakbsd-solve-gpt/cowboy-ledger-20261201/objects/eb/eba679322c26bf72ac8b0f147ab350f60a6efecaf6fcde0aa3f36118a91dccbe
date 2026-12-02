#!/bin/bash
set -e
D=/root/work/shared/weakbsd-solve-gpt
F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
W=$D/campaign3-residue-inverse
export D F W
cd "$F"
lake env bash -c 'export LEAN_PATH="$F/.lake/build/lib/lean:$D:$D/campaign2:$D/fearless-round3-build:$D/fearless-campaign-build:$W:$LEAN_PATH"; lean -j2 --root="$W" -o "$W/$1.olean" "$W/$1.lean"' _ "$1"
