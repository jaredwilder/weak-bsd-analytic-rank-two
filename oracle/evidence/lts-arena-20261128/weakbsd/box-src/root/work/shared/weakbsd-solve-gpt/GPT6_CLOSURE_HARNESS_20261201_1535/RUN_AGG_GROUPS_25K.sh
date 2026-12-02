#!/usr/bin/env bash
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535
export D
"$D/env.sh" bash -c '
 set -euo pipefail
 for i in 00 01 02 03; do printf "CoeffGroupsAgg_%s\n" "$i"; done | xargs -P 4 -I "{}" bash -c '\''
  set -euo pipefail
  f="$D/$1.lean"
  if [[ -s "$D/$1.olean" ]]; then echo "CACHED $1"; exit 0; fi
  for dep in $(grep "^import CoeffDataGroup25K_" "$f" | awk "{print \$2}"); do
    while [[ ! -s "$D/$dep.olean" ]]; do sleep 8; done
  done
  lean --root=/root/work/shared/weakbsd-solve-gpt -o "$D/$1.olean" "$f" > "$D/$1.log" 2>&1 || { echo "FAIL_COMPILE $1"; tail -65 "$D/$1.log"; exit 1; }
  if grep -Eq "sorryAx|error:" "$D/$1.log"; then echo "FAIL_AXIOM $1"; exit 1; fi
  echo "VERIFIED $1"
 '\'' _ "{}"
' | tee "$D/COEFF_GROUPAGG_25K_REPLAY.full.log"
[ "$(find "$D" -maxdepth 1 -name 'CoeffGroupsAgg_*.olean' | wc -l)" = '4' ]
echo 'ALL_4_HIERARCHICAL_COEFF_AGGREGATES_VERIFIED'
