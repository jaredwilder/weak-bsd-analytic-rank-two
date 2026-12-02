#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt
PROJECT=/root/arena/slots/fable-bsd/.oma/formal-conjectures
BIN=/root/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean
BASE="$(cd "$PROJECT" && lake env printenv LEAN_PATH)"
cd "$D"
export LEAN_PATH="$D:$BASE"
for f in GPT62EulerZero GPT62PrimePowerBridge GPT62RationalEulerMult GPT62ModularityFull GPT62ModularityUnconditional GPT62PrimeToContinuation GPT62PrimeToContinuationNoHM GPT62PrimePowerControls GPT62GammaUnit; do
  "$BIN" -o "$f.olean" "$f.lean" > "$f.replay.log" 2>&1
  if grep -Fq 'sorryAx' "$f.replay.log"; then echo "BAD axiom $f"; exit 1; fi
  echo "CLEAN $f"
done
# Whole theorem is intentionally fired but EXPECTED NOT TO CLOSE.
cd "$PROJECT"
set +e
lake env lean "$D/GPT62WholeStep1.lean" > "$D/GPT62WholeStep1.replay.log" 2>&1
code=$?
set -e
echo "FULL_TARGET_EXIT=$code (must be 0 with no sorryAx before claiming BSD)"
if [ "$code" -eq 0 ]; then
  grep -F 'sorryAx' "$D/GPT62WholeStep1.replay.log" && exit 1
fi
echo 'Kernel run complete. No full BSD theorem claimed.'
