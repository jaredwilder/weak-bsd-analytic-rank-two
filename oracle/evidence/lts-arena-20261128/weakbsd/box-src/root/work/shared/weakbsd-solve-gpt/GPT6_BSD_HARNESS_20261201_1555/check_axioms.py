#!/usr/bin/env python3
import sys,re
from pathlib import Path
src=Path(sys.argv[1]); log=Path(sys.argv[2])
code=src.read_text(); out=log.read_text()
assert 'error:' not in out and 'sorryAx' not in out, (src, out[-900:])
names=re.findall(r'^#print axioms\s+([^\s]+)',code,re.M)
claims=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",out,re.S)
assert len(names)==len(claims),(src,names,claims,out[-1400:])
for name,(printed,axioms) in zip(names,claims):
  assert printed.endswith('.'+name) or printed==name,(src,name,printed)
  if axioms:
    aset={a.strip() for a in axioms.split(',')}
    assert aset <= {'propext','Classical.choice','Quot.sound'},(src,name,aset)
print('LEAN_STANDARD_AXIOMS_ONLY',src.name,len(names),'audits')
