#!/usr/bin/env bash
set -eu
D="$(cd "$(dirname "$(readlink -f "$0")")" && pwd)"
F=/root/arena/slots/fable-bsd/.oma/formal-conjectures
cd "$F"
export D F
lake env bash -c '
  export LEAN_PATH="$F/.lake/build/lib/lean:$D:$LEAN_PATH"
  lean --version
  for f in GPTConsolidatedFinalCore GPTConsolidatedNormalization GPTConsolidatedControls GPTConsolidatedR2ExactAudit; do
    lean "$D/$f.lean"
  done
  set +e
  for f in "$D/GPTDoctrineRounds"/Batch*.lean; do
    lean "$f"
    printf "%s exit=%s (whole target remains open)\n" "$f" "$?"
  done
'
