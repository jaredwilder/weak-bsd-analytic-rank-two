#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/CROSS_CLOSE_CUBIC_CHEBOTAREV_20261202
source "$D/ENV.sh"
D=$S/CROSS_CLOSE_CUBIC_CHEBOTAREV_20261202
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$D"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$D/PEER_SHA256SUMS")
while read -r m; do
  echo "START $m"
  lake env lean --root="$D" -o "$D/$m.olean" "$D/$m.lean" > "$D/$m.replay.log" 2>&1 || { cat "$D/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$D/$m.replay.log"; then cat "$D/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done < "$D/MODULES.txt"
python3 - "$D" <<'PY'
import re,pathlib,sys
d=pathlib.Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
n=0
for mod in (d/'MODULES.txt').read_text().splitlines():
    expected=re.findall(r'^#print axioms (\S+)',(d/(mod+'.lean')).read_text(),re.M)
    found=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(d/(mod+'.replay.log')).read_text(),re.S)
    assert len(expected)==len(found),(mod,expected,found)
    for name,axioms in found:
        assert name.rsplit('.',1)[-1] in expected,(mod,name)
        assert set(s.strip() for s in axioms.split(',') if s.strip())<=allowed,(mod,name,axioms)
    n+=len(found)
assert n==19,n
print(f'AXIOM_AUDIT_PASS modules=10 endpoints={n}')
PY
echo 'ARITHMETIC_PRESCRIBED_CUBIC_FROBENIUS_DEGREE9_AND18_KERNEL_PASS__BSD_OPEN'
