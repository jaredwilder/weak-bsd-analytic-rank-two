#!/usr/bin/env bash
set -euo pipefail
export D=/root/work/shared/weakbsd-solve-gpt
export W="$D/campaign2"
export F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$F"
lake env bash -c '
set -e
export LEAN_PATH="$F/.lake/build/lib/lean:$D:$W:$LEAN_PATH"
for m in EulerCorrection Residue MeromorphicFinite Convolution ClearingPatch HalfplanePatch ResidueBand Joint Controls WholeEquivalent ArithmeticResidue PrimeLog LocalEuler; do
  lean --root="$W" -o "$W/$m.olean" "$W/$m.lean" > "$W/$m.replay.log" 2>&1
  if grep -Eq "sorryAx|error:" "$W/$m.replay.log"; then cat "$W/$m.replay.log"; exit 1; fi
  echo "CLEAN $m"
done
'
