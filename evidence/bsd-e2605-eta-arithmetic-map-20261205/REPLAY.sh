#!/usr/bin/env bash
set -euo pipefail
REL=$(cd "$(dirname "$0")" && pwd)
cd "$REL"
sha256sum -c SOURCE_SHA256SUMS
sha256sum -c PEER_SHA256SUMS
for m in Ramanujan EtaHauptmodul EtaDifferential EtaODE BaseMapCore BaseMapPower BaseMapODE BaseCoordinates PrimitiveMatch LocalMatch GlobalMatch TorsionTranslate AlgebraicPrimitive; do
  "$REL/fire.sh" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$REL/$m.log"; then cat "$REL/$m.log"; exit 1; fi
  echo "PASS $m"
done
python3 - <<'PY'
import re,pathlib
allowed={'propext','Classical.choice','Quot.sound'}
rows={}
for p in pathlib.Path('.').glob('*.log'):
    if p.name=='REPLAY.full.log': continue
    for name,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",p.read_text()):
        assert set(filter(None,ax.split(', '))) <= allowed,(name,ax)
        rows[name]=ax
assert len(rows)==33,len(rows)
print('AXIOM_AUDIT',len(rows),'unique endpoints, standard axioms only')
PY
