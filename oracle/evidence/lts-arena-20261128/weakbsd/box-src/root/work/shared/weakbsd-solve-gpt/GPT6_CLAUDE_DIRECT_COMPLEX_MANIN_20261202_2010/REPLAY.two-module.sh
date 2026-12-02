#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
N=$S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010
source "$N/ENV.sh"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$N" && sha256sum -c SHA256SUMS)
(cd "$S" && sha256sum -c "$N/PEER_SHA256SUMS")
for m in E34GenuineComplexManin E34GenuineComplexFarey; do
  lake env lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.replay.log" 2>&1 || { cat "$N/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$N/$m.replay.log"; then cat "$N/$m.replay.log"; exit 1; fi
  echo "KERNEL_PASS $m"
done
python3 - "$N" <<'PY'
import re,sys,pathlib
D=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
for mod in 'E34GenuineComplexManin','E34GenuineComplexFarey':
 s=(D/(mod+'.lean')).read_text(); l=(D/(mod+'.replay.log')).read_text()
 e=re.findall(r'^#print axioms (\S+)',s,re.M)
 f=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",l,re.S)
 assert len(e)==len(f)==1,(mod,e,f)
 for name,axioms in f:
  assert name.rsplit('.',1)[-1] in e,(mod,name)
  assert set(x.strip() for x in axioms.split(',') if x.strip())==allowed,(mod,axioms)
print('AXIOM_AUDIT_PASS modules=2 endpoints=2 standard_only')
PY
echo 'E34_GENUINE_COMPLEX_FAREY_CONDUCTOR136_DIRECT_KERNEL_PASS__BIRCH_PERIOD_LINK_OPEN'
