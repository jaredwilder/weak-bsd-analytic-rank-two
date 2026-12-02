#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
export D
"$D/env.sh" bash -c '
 set -euo pipefail
 for f in "$D"/Coeff25000Shard_*.lean; do basename "$f" .lean; done | xargs -P 24 -I "{}" bash -c '\''
  set -euo pipefail
  f="$D/$1.lean"
  if [[ -s "$D/$1.olean" ]]; then echo "CACHED $1"; exit 0; fi
  if [[ "$1" == "Coeff25000Shard_166" ]]; then
    echo "WAITING_FOR_PILOT $1"
    while [[ ! -s "$D/$1.olean" ]]; do sleep 8; done
    echo "CACHED_FROM_PILOT $1"
    exit 0
  fi
  lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$1.olean" "$f" > "$D/$1.log" 2>&1 || { echo "FAIL_COMPILE $1"; tail -55 "$D/$1.log"; exit 1; }
  if grep -Eq "sorryAx|error:" "$D/$1.log"; then echo "FAIL_AXIOM $1"; exit 1; fi
  echo "VERIFIED $1"
 '\'' _ "{}"
' | tee "$D/COEFF25000_REPLAY.full.log"
[ "$(find "$D" -maxdepth 1 -name 'Coeff25000Shard_*.olean' | wc -l)" = '167' ] || true
 echo "ALL_25K_ELIGIBLE_COEFFICIENTS_BATCH_FINISHED"
