#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
export D
"$D/env.sh" bash -c '
 set -euo pipefail
 for i in $(seq -w 0 43); do printf "CoeffGroup25K_%03d\n" "$((10#$i))"; done | xargs -P 10 -I "{}" bash -c '\''
  set -euo pipefail
  f="$D/$1.lean"
  if [[ -s "$D/$1.olean" ]]; then echo "CACHED $1"; exit 0; fi
  # Depend on true kernel-compiled coefficient-shard proofs, not a CSV.
  for dep in $(grep "^import Coeff" "$f" | awk "{print \$2}"); do
    while [[ ! -s "$D/$dep.olean" ]]; do
      sleep 5
    done
  done
  lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$1.olean" "$f" > "$D/$1.log" 2>&1 || { echo "FAIL_COMPILE $1"; tail -50 "$D/$1.log"; exit 1; }
  if grep -Eq "sorryAx|error:" "$D/$1.log"; then echo "FAIL_AXIOM $1"; exit 1; fi
  echo "VERIFIED $1"
 '\'' _ "{}"
' | tee "$D/COEFF_GROUP_25K_REPLAY.full.log"
[ "$(find "$D" -maxdepth 1 -name 'CoeffGroup25K_*.olean' | wc -l)" = '44' ]
echo 'ALL_44_COEFFICIENT_LIST_GROUPS_VERIFIED'
