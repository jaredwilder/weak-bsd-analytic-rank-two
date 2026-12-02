from math import gcd
from fractions import Fraction as Q

from collections import Counter
import json
N=32
def canon(c,d):
 c%=N;d%=N
 if d%2:return c*pow(d,-1,N)%N,1
 return 1,d*pow(c,-1,N)%N
keys=sorted({canon(c,d) for c in range(N) for d in range(N) if gcd(gcd(c,d),N)==1})
idx={k:i for i,k in enumerate(keys)}
def ix(c,d):return idx[canon(c,d)]
def egcd(a,b):
 if not b:return (a,1,0)
 g,x,y=egcd(b,a%b);return g,y,x-a//b*y
def lift(c,d):
 # all normalized representatives already coprime
 g,a,v=egcd(d,c);assert g==1
 return a,-v,c,d
def toinf(r):
 # signed symbol vector for path infinity -> r, convergents
 v=Counter()
 if r is None:return v
 a,b=r.numerator,r.denominator
 p0,q0,p1,q1=0,1,1,0
 while b:
  t,a,b=a//b,b,a%b
  p2,q2=t*p1+p0,t*q1+q0
  det=p2*q1-p1*q2
  assert abs(det)==1
  v[ix(p2*0+q2,det*q1)]+=1
  p0,q0,p1,q1=p1,q1,p2,q2
 return v
def path(a,b):
 v=toinf(b);v.subtract(toinf(a));return v
def vec(v):return [v.get(i,0) for i in range(len(keys))]
def frac(a,c):return Q(a,c) if c else None
def trans(r,p,j):return None if r is None else (r+j)/p
def tmul(r,p):return None if r is None else p*r
def jacobi(a,n):
 a%=n;s=1
 while a:
  while a%2==0:
   a//=2
   if n%8 in (3,5):s=-s
  a,n=n,a
  if a%4==n%4==3:s=-s
  a%=n
 return s if n==1 else 0
def relations(eps):
 rows=[]
 for c,d in keys:
  i=ix(c,d)
  v=Counter([i,ix(d,-c)]);rows.append(vec(v))
  v=Counter([i,ix(d,-c-d),ix(-c-d,c)]);rows.append(vec(v))
  v=Counter([ix(-c,d)]);v[i]-=eps;rows.append(vec(v))
  a,b,c,d=lift(c,d); x,y=frac(b,d),frac(a,c)
  for p,ap in [(3,0),(5,-2)]:
   v=path(tmul(x,p),tmul(y,p))
   for j in range(p):v.update(path(trans(x,p,j),trans(y,p,j)))
   v[i]-=ap;rows.append(vec(v))
 return rows
def rref(rows):
 a=[[Q(x) for x in r] for r in rows]; p=[]; k=0
 for j in range(len(a[0])):
  i=next((i for i in range(k,len(a)) if a[i][j]),None)
  if i is None:continue
  a[k],a[i]=a[i],a[k]; z=a[k][j];a[k]=[x/z for x in a[k]]
  for i in range(len(a)):
   if i!=k and a[i][j]:
    z=a[i][j];a[i]=[x-z*y for x,y in zip(a[i],a[k])]
  p.append(j);k+=1
 return a,p
def run(d):
 eps=jacobi(-1,d)
 mat=relations(eps); rr,piv=rref(mat); free=[i for i in range(len(keys)) if i not in piv]; basis=[]
 for j in free:
  vv=[Q(0)]*len(keys); vv[j]=Q(1)
  for i,k in enumerate(piv):vv[k]=-rr[i][j]
  basis.append(vv)
 assert len(basis)==1
 # normalization using 0->oo (even), 1/4->oo (odd)
 ref=path(Q(0) if eps==1 else Q(1,4),None)
 v=basis[0];scale=sum(v[i]*x for i,x in ref.items());assert scale
 v=[x/scale for x in v]
 weights=Counter()
 for b in range(1,d):
  ch=jacobi(b,d)
  if ch:
   for i,x in toinf(Q(b,d)).items():weights[i]-=ch*x
 ratio=sum(v[i]*x for i,x in weights.items())
 print('d',d,'eps',eps,'rows',len(mat),'rank',len(piv),'nullity',len(basis),'ratio',ratio,flush=True)
 return dict(d=d,eps=eps,keys=keys,rows=mat,weights=vec(weights),v=list(map(str,v)),ratio=str(ratio),reference=vec(ref))
if __name__=='__main__':
 results=[run(d) for d in (2605,80755)]
 open('symbol.json','w').write(json.dumps(results,indent=2))
