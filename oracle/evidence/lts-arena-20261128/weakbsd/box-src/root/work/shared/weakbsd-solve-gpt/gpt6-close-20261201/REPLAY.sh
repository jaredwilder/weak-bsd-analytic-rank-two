#!/usr/bin/env bash
# Independent deterministic Lean 4.33.1 replay for THIS lane.
# Full unrestricted weak BSD is NOT claimed; GZK is explicitly a premise.
set -euo pipefail
D=/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201
B=/root/work/shared/weakbsd-solve-gpt
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
echo '=== GPT6 E2605 close replay starting ==='
echo "git=$(git rev-parse HEAD)"
lean --version
for module in \
    GZKRank3Bridge \
    GZKPairJet \
    E2605OneMomentClose \
    CornerEnvelope \
    CornerIntegralEnvelope \
    HeatScale \
    HeatOrderScale \
    BlockBridge \
    E2605ExplicitSelfDual \
    E2605RealHeat \
    E2605NormalizedRapid \
    E2605NormalizedOrder \
    E2605Moment3Close
do
  echo "CHECK $module"
  lake env bash -c 'LEAN_PATH="/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt:$LEAN_PATH" lean --root="$0" -o "$1" "$2"' \
      "$D" "$D/$module.olean" "$D/$module.lean" \
      > "$D/replay_$module.log" 2>&1 || {
         cat "$D/replay_$module.log"
         echo "ERROR $module"
         exit 1
      }
  if grep -q 'sorryAx\|error:' "$D/replay_$module.log"; then
    cat "$D/replay_$module.log"
    echo "REJECTED $module : sorryAx or compilation error"
    exit 1
  fi
  echo "CLEAN $module"
done
echo 'REPLAY ALL 13 OWN LEAN MODULES CLEAN'
echo '=== RUN OUTWARD-RATIONAL NUMERICAL CERTIFICATE (NOT LEAN KERNEL) ==='
python3 -u "$D/E2605Moment3ExactInterval.py" 8 > "$D/replay_M3_H8.log"
python3 -u "$D/E2605Moment3ExactInterval.py" 16 > "$D/replay_M3_H16.log"
python3 - <<'PY'
import json
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201')
for h in (8,16):
    x=json.loads((D/f'E2605_M3_interval_H{h}.json').read_text())
    assert x['positive_lower_bound'] is True
    assert x['double_precision_used'] is False
    assert x['LEAN_KERNEL_PROVED'] is False
    print('EXTERNAL RATIONAL M3',h,'PANELS',x['total_panels'],
        'INTEGER ENCLOSURE',x['total_moment_interval_integer'])
print('FULL UNRESTRICTED WEAK BSD: NOT PROVED')
print('GZK RANK-ONE IMPLICATION: CLASSICALLY VALID, NOT YET FORMALIZED IN LEAN')
print('E2605 THIRD-MOMENT NUMERIC CERTIFICATE: NOT YET EXECUTED AS A LEAN THEOREM')
PY
