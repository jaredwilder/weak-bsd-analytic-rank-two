#!/usr/bin/env bash
set -eo pipefail
REL=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
for m in CycloFrob TorsionCyclo SelectedAction SelectedPrimeAction E2605SeedAction AuxiliaryPrime FullVector ArbitraryPair InertiaBridge UnramifiedPair; do
  "$REL/fire.sh" -o "$REL/$m.olean" "$REL/$m.lean" > "$REL/$m.log" 2>&1 || { cat "$REL/$m.log"; exit 1; }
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
