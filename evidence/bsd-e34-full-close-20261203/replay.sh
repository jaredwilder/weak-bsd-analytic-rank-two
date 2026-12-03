#!/usr/bin/env bash
set -euo pipefail
D="$(cd "$(dirname "$0")" && pwd)"
cd "$D"
mkdir -p receipts/replay
for m in E34Moment Coeff TableData TableShard{00..29} Table PanelCore Node{00..21} Panel{00..20} AssemblyCore E34FullClose; do
  ./fire.sh -o "$D/$m.olean" "$D/$m.lean" > "receipts/replay/$m.log" 2>&1
  ! grep -E 'sorryAx|error:|declaration uses .sorry.' "receipts/replay/$m.log"
  echo 0 > "receipts/replay/$m.exit"
done
grep 'depends on axioms:' receipts/replay/E34FullClose.log
