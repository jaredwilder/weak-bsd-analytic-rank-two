#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
cd "$D"
mkdir -p receipts/replay
for m in E34FareyLink E34Central E34Fricke E34Lower E34RankComparison; do
  ./fire.sh --deps "$D/$m.lean" > "receipts/replay/$m.deps"
  ./fire.sh -o "$D/$m.olean" "$D/$m.lean" > "receipts/replay/$m.log" 2>&1
  grep 'depends on axioms:' "receipts/replay/$m.log"
  ! grep -E 'sorryAx|error:|declaration uses .sorry.' "receipts/replay/$m.log"
  echo 0 > "receipts/replay/$m.exit"
done
