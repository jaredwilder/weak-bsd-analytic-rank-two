#!/bin/bash
set -eu
D=/root/work/shared/weakbsd-solve-gpt
W="$D/cowboy-ledger-20261201"
F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
export D W F
cd "$F"
lake env bash -c 'export LEAN_PATH="$F/.lake/build/lib/lean:$W/build:$D:$D/campaign2:$D/fearless-round3-build:$D/fearless-campaign-build:$D/campaign3-residue-inverse:$LEAN_PATH"; lean -j2 --root="$W" "$@"' _ "$@"
