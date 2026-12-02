#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
N=$S/GPT6_CLAUDE_DIRECT_COMPLEX_MANIN_20261202_2010
source "$N/ENV.sh"
cd "$BSD_REPO"
test "$(git rev-parse HEAD)" = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
(cd "$N" && sha256sum -c SHA256SUMS)
(cd "$S" && sha256sum -c "$N/PEER_SHA256SUMS")
for m in BirchTwist $(cat "$N/MODULES.txt"); do
  echo "START $m"
  lake env lean --root="$N" -o "$N/$m.olean" "$N/$m.lean" > "$N/$m.replay.log" 2>&1 || { cat "$N/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$N/$m.replay.log"; then cat "$N/$m.replay.log"; exit 1; fi
  echo "KERNEL_PASS $m"
done
python3 - "$N" <<'PY'
import re,sys,pathlib
D=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}; count=0
for mod in ['BirchTwist']+(D/'MODULES.txt').read_text().splitlines():
 s=(D/(mod+'.lean')).read_text(); l=(D/(mod+'.replay.log')).read_text()
 e=re.findall(r'^#print axioms (\S+)',s,re.M)
 f=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",l,re.S)
 assert len(e)==len(f),(mod,e,f)
 for name,axioms in f:
  assert (name in e or name.rsplit('.',1)[-1] in e),(mod,name)
  assert set(x.strip() for x in axioms.split(',') if x.strip())==allowed,(mod,axioms)
 count+=len(f)
assert count == 24,count
print(f'AXIOM_AUDIT_PASS modules=13 endpoints={count} standard_only')
PY
echo 'E34_NATIVE_RANK2_GENUINE_EULER_GOOD_PRIMES_17_CHI136_FAREY_GAUSS_TWIST_KERNEL_PASS__BAD2_L1_OPEN'
