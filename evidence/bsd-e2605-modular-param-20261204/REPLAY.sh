#!/usr/bin/env bash
set -euo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$REL"
sha256sum -c SOURCE_SHA256SUMS
sha256sum -c PEER_SHA256SUMS
for m in TwistLaw TwistSum NativeTwist Cusp2605 AffinePrimitive GaussianPeriods BasePeriods TwistedPeriods NormalizedMap Nonconstant; do
  "$REL/fire.sh" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$REL/$m.log"; then cat "$REL/$m.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 - <<'PY'
import re,pathlib
allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for p in pathlib.Path('.').glob('*.log'):
 for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.read_text()):
  assert set(x.strip() for x in a.split(',') if x.strip())<=allowed,(n,a)
  rows.append(n)
assert len(rows)==26 and len(set(rows))==26,rows
print('AXIOM_AUDIT_OK',len(rows))
PY
