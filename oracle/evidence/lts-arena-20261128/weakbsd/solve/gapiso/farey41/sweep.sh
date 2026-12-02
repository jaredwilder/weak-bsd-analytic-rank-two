#!/usr/bin/env bash
# certificate sweep over primes p = 1 mod 8 below $1, then PARI analytic rank of y^2 = x^3 - p^2 x on the box
cd "$(dirname "$0")" || exit 2
: > sweep.log
for p in $(python -c "from sympy import primerange; print(' '.join(str(p) for p in primerange(3,$1) if p%8==1))"); do
  PYTHONUNBUFFERED=1 python genN.py "$p" >> sweep.log 2>&1
done
echo "CERT: $(grep -c CERT sweep.log)  OBSTRUCTION: $(grep -c OBSTRUCTION sweep.log)"
grep CERT sweep.log | sed 's/ rank.*//' | tr '\n' ' '; echo
P=$(grep -oE "N=[0-9]+" sweep.log | sed 's/N=//' | tr '\n' ',' | sed 's/,$//')
bash "C:/Users/jared/Local Sites/woocommerce-enterprise/oracle/evidence/lts-arena-20261128/box.sh" run "echo 'v=[$P]; for(i=1,#v,n=v[i]; E=ellinit([0,0,0,-n^2,0]); print(n,\" \",ellanalyticrank(E)[1]))' | gp -q" > pari.log 2>&1
python - <<'PY'
import re
cert={int(m.group(1)):('CERT' in l) for l in open('sweep.log') for m in [re.search(r'N=(\d+)',l)] if m}
rk={int(a):int(b) for a,b in (l.split() for l in open('pari.log') if len(l.split())==2 and l.split()[0].isdigit())}
agree=sum(1 for p in cert if p in rk and cert[p]==(rk[p]>=2))
print("compared",len([p for p in cert if p in rk]),"agree",agree)
print("disagree",[(p,cert[p],rk.get(p)) for p in cert if p in rk and cert[p]!=(rk[p]>=2)])
print("rank histogram",{r:sum(1 for p in rk if rk[p]==r) for r in sorted(set(rk.values()))})
PY
