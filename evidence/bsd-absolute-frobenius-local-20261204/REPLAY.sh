#!/usr/bin/env bash
set -eo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source /root/work/shared/weakbsd-solve-gpt/GPT6_H1_GZK_UNRESTRICTED_DIRECT_20261202_1857/ENV.sh
export LEAN_PATH="$REL:$LEAN_PATH"
test "$(git rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
for m in AbsoluteFrob AbsoluteCompact AbsolutePrescribed AbsolutePrime AbsoluteResidue ResidueLocal E2605AbsoluteDetection E2605LocalNonspan E2605Inert E2605InertLocal; do
  lake env lean --root="$REL" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1 || { cat "$REL/$m.log"; exit 1; }
  if grep -Eq 'sorryAx|error:' "$REL/$m.log"; then cat "$REL/$m.log"; exit 1; fi
  echo "KERNEL_CLEAN $m"
done
python3 - "$REL" <<'PY'
import re,sys,pathlib
p=pathlib.Path(sys.argv[1]); allowed={'propext','Classical.choice','Quot.sound'}
rows=[]
for f in sorted(p.glob('*.log')):
 for n,a in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", f.read_text()):
  assert set(a.split(', '))<=allowed,(n,a)
  rows.append(n)
assert len(set(rows))==23,rows
print('REPLAY_PASS 10 modules; 23 standard-axiom endpoints; BSD_OPEN')
PY
