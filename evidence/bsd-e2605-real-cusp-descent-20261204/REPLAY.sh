#!/usr/bin/env bash
set -euo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
cd "$REL"
sha256sum -c SOURCE_SHA256SUMS
sha256sum -c PEER_SHA256SUMS
for m in SquareConj RealScale UnitRotation PointConj CMConjMatrices RealDescent CuspPrimitiveCore AllCuspPrimitive CuspMap; do
  "$REL/fire.sh" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1
  if grep -Eq 'sorryAx|error:' "$REL/$m.log"; then cat "$REL/$m.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 - <<'PY'
import re, pathlib
names=[]
for name in "SquareConj RealScale UnitRotation PointConj CMConjMatrices RealDescent CuspPrimitiveCore AllCuspPrimitive CuspMap".split():
    t=pathlib.Path(name+".log").read_text()
    for n, a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", t):
        assert set(a.split(", ")) <= {"propext","Classical.choice","Quot.sound"}, (n,a)
        names.append(n)
assert len(names)==len(set(names))==30, names
print("AXIOM_AUDIT_OK", len(names))
PY
