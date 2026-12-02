#!/usr/bin/env bash
# sweepK.sh LIMIT : Kronecker-character Farey certificate for every odd squarefree n in [3, LIMIT),
# against PARI analytic rank of y^2 = x^3 - n^2 x. Pass line: CERT <=> analytic rank >= 1 (L(E_n,1) = 0).
cd "$(dirname "$0")" || exit 2
: > sweepK.log
for n in $(python -c "from sympy import factorint; print(' '.join(str(n) for n in range(3,$1,2) if all(e==1 for e in factorint(n).values())))"); do
  PYTHONUNBUFFERED=1 python genK.py "$n" >> sweepK.log 2>&1
done
echo "CERT: $(grep -c CERT sweepK.log)  OBSTRUCTION: $(grep -c OBSTRUCTION sweepK.log)  ERR: $(grep -c Error sweepK.log)"
P=$(grep -oE "N=[0-9]+" sweepK.log | sed 's/N=//' | tr '\n' ',' | sed 's/,$//')
bash "C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh" run "echo 'v=[$P]; for(i=1,#v,n=v[i]; E=ellinit([0,0,0,-n^2,0]); print(n,\" \",ellanalyticrank(E)[1]))' | gp -q" > pariK.log 2>&1
python - <<'PY'
import re
cert={int(m.group(1)):('CERT' in l) for l in open('sweepK.log') for m in [re.search(r'N=(\d+)',l)] if m}
rk={int(a):int(b) for a,b in (l.split() for l in open('pariK.log') if len(l.split())==2 and l.split()[0].isdigit())}
both=[p for p in cert if p in rk]
agree=sum(1 for p in both if cert[p]==(rk[p]>=1))
print("compared",len(both),"agree (CERT <=> rank>=1)",agree)
print("disagree",[(p,cert[p],rk[p]) for p in both if cert[p]!=(rk[p]>=1)][:20])
from collections import Counter
print("rank histogram among CERT",Counter(rk[p] for p in both if cert[p]))
print("rank histogram among OBSTRUCTION",Counter(rk[p] for p in both if not cert[p]))
PY
