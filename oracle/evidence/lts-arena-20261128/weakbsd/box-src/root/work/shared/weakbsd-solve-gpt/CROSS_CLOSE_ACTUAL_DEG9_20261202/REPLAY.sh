#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
TGT=$S/CROSS_CLOSE_ACTUAL_DEG9_20261202
source "$TGT/ENV.sh"
TGT=$S/CROSS_CLOSE_ACTUAL_DEG9_20261202
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$TGT"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$TGT/PEER_SHA256SUMS")
while read -r m; do
  echo "START $m"
  lake env lean --root="$TGT" -o "$TGT/$m.olean" "$TGT/$m.lean" > "$TGT/$m.replay.log" 2>&1 || { cat "$TGT/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$TGT/$m.replay.log"; then cat "$TGT/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done < "$TGT/MODULES.txt"
python3 - "$TGT" <<'PY'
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
assert n==14,n
print(f'AXIOM_AUDIT_PASS modules=4 endpoints={n}')
PY
echo 'CONTINUOUS_PAIR_ACTUAL_FINITE_GALOIS_DEGREE9_SEPARATING_ARITHMETIC_FROBENIUS_KERNEL_PASS__BSD_OPEN'
