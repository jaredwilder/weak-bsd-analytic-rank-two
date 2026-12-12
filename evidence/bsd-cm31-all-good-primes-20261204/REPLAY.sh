#!/usr/bin/env bash
set -euo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$REL"
sha256sum -c SOURCE_SHA256SUMS
sha256sum -c PEER_SHA256SUMS
for m in JacobiLift NormChar QuarticTrace GeneralCount GlobalResidue NativeGood AllInert AllInertNative DegreeOne InertProduct SplitPlaces SplitProduct Coverage AllGood; do
  "$REL/fire.sh" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$REL/$m.log"; then cat "$REL/$m.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 - <<'PY'
import re,pathlib
allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for p in pathlib.Path('.').glob('*.log'):
 if p.name=='REPLAY.full.log':continue
 for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.read_text()):
  assert set(x.strip() for x in ax.split(',') if x.strip())<=allowed,(name,ax)
  rows.append(name)
assert len(rows)==36,rows
print('AXIOM_AUDIT_OK',len(rows))
PY
