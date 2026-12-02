#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
N=$S/FULL_BSD_NERON_TATE_GZ_NORMALIZED_20261202_1948
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$N"; sha256sum -c SHA256.sources)
(cd "$S"; sha256sum -c "$N/PEER_SHA256.sources")
source "$N/ENV.sh"
while read -r m; do
  echo "START $m"
  lake env lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.replay.log" 2>&1 || { cat "$N/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$N/$m.replay.log"; then cat "$N/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done < "$N/MODULES.txt"
python3 - "$N" <<'PY'
import re,sys,pathlib
D=pathlib.Path(sys.argv[1]); count=0
allowed={'propext','Classical.choice','Quot.sound'}
for m in (D/'MODULES.txt').read_text().splitlines():
  source=(D/(m+'.lean')).read_text(); log=(D/(m+'.replay.log')).read_text()
  endpoints=re.findall(r'^#print axioms (\S+)',source,re.M)
  found=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log,re.S)
  assert len(endpoints)==len(found),(m,endpoints,found)
  for name,axioms in found:
    assert name.rsplit('.',1)[-1] in endpoints,(m,name)
    assert set(a.strip() for a in axioms.split(',') if a.strip())<=allowed,(m,name,axioms)
  count+=len(found)
assert count == 15,count
print(f'AXIOM_AUDIT_PASS modules=3 endpoints={count}')
PY
echo 'E2605_TRUE_K31_NATIVE_PEER_CURVE_GZ_NORMALIZED_NERON_TATE_HEIGHT_PAIRING_KERNEL_PASS__GZK_FULL_BSD_OPEN'
