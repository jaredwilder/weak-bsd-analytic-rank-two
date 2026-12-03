#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$D"
mkdir -p receipts
for item in KernelRoutes:kernel ContinuationRoute:continuation KernelIndex:index RouteJoin:continuation_index RankThreshold:threshold Probe:probe; do
  src=${item%:*}
  tag=${item#*:}
  rm -f "receipts/$tag.exit"
  rc=0
  ./fire.sh -o "$D/$src.olean" "$D/$src.lean" > "receipts/$tag.log" 2>&1 || rc=$?
  printf '%s\n' "$rc" > "receipts/$tag.exit"
  if [ "$rc" -ne 0 ]; then tail -30 "receipts/$tag.log"; exit "$rc"; fi
  if grep -q 'sorryAx\|declaration uses .sorry.' "receipts/$tag.log"; then
    echo "ERROR: untrusted axiom in $src" >&2; exit 1
  fi
  echo "PASS $src"
done
./route_compiler.py --inventory --self-test
