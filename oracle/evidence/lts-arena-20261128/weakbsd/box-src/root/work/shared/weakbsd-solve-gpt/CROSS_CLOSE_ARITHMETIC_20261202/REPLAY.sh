#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
D=$S/CROSS_CLOSE_ARITHMETIC_20261202
source "$D/ENV.sh"
D=$S/CROSS_CLOSE_ARITHMETIC_20261202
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
import re, pathlib, sys
d=pathlib.Path(sys.argv[1])
allowed={'propext','Classical.choice','Quot.sound'}
n=0
for m in (d/'MODULES.txt').read_text().splitlines():
    expected=re.findall(r'^#print axioms (\S+)',(d/(m+'.lean')).read_text(),re.M)
    found=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(d/(m+'.replay.log')).read_text())
    assert len(expected)==len(found),(m,expected,found)
    for name,ax in found:
        assert name.rsplit('.',1)[-1] in expected,(m,name)
        assert set(ax.split(', '))<=allowed,(m,name,ax)
    n+=len(found)
assert n==32,n
print(f'AXIOM_AUDIT_PASS modules=10 endpoints={n}')
PY
echo 'ARITHMETIC_FROBENIUS_FINITE_KUMMER_REDUCTION_KERNEL_PASS__BSD_OPEN'
