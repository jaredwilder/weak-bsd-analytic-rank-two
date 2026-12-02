#!/usr/bin/env bash
set -euo pipefail
S=/root/work/shared/weakbsd-solve-gpt
T=$S/CROSS_CLOSE_HARDEST_CM3_20261202
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
(cd "$T"; sha256sum -c SHA256SUMS)
(cd "$S"; sha256sum -c "$T/PEER_SHA256SUMS")
echo 'START PARITY DEPENDENCY REPLAY'
bash "$S/CROSS_CLOSE_HARDEST_PARITY_20261202/REPLAY.sh"
echo 'KERNEL_CLEAN PARITY DEPENDENCY'
source "$T/ENV.sh"
T=$S/CROSS_CLOSE_HARDEST_CM3_20261202
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
while read -r m; do
  echo "START $m"
  lake env lean --root="$T" -o "$T/$m.olean" "$T/$m.lean" > "$T/$m.replay.log" 2>&1 || { cat "$T/$m.replay.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$T/$m.replay.log"; then cat "$T/$m.replay.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done < "$T/MODULES.txt"
python3 - "$T" <<'PY'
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
assert n==30,n
print(f'AXIOM_AUDIT_PASS modules=16 endpoints={n}')
PY
echo 'ACTUAL_E2605_UNCONDITIONAL_ORDER_SIX_RATIONAL_FROBENIUS_CANONICAL_KUMMER_KERNEL_PASS__BSD_STILL_OPEN'
