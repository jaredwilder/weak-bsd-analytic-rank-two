#!/usr/bin/env python3
"""Independent pure-Fraction test whether the original q(t) brackets
can be justified by the EXISTING kernel-clean degree 33 expTaylor
plus 1e-37 envelope. It is not a Lean theorem until emitted and checked.
"""
import json
from fractions import Fraction as Q
from pathlib import Path
from math import factorial
D=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201')
root=Path('/root/work/shared/weakbsd-solve-gpt')
obj=json.loads((root/'FearlessGridWitness.json').read_text())
rows=obj['rows']; S=obj['S']
assert len(rows)==617 and S==10**35
cl=Q(4263803,10**10);cu=Q(4263804,10**10);e=Q(1,10**37)
nodes=[r[0] for r in rows]+[rows[-1][1]]
def poly(x,M=34):
 y=Q(1);v=y
 for j in range(1,M):
  y=-y*x/j;v+=y
 return v
def orig_expneg(x):
 k=0
 while x>1:x/=2;k+=1
 y=Q(1);v=y;u=None
 for j in range(1,34):
  y=-y*x/j;v+=y
  if j==32:u=v
 assert 0<v<=u<=1
 lb=v.numerator*S//v.denominator
 ub=-(-u.numerator*S//u.denominator)
 def sqlo(a):return a*a//S
 def sqhi(a):return (a*a+S-1)//S
 l,h=lb,ub
 for _ in range(k):
  l=sqlo(l);h=sqhi(h)
 return k,lb,ub,l,h
valid=0;bad=[];smallerr=0
records=[]
for idx,node in enumerate(nodes):
 t=Q(node,S)
 ku,a,au,ql,unused=orig_expneg(cu*t)
 kl,bl,b,unused,qh=orig_expneg(cl*t)
 k=max(ku,kl)
 argU=cu*t/Q(2)**k;argL=cl*t/Q(2)**k
 pu=poly(argU);pl=poly(argL)
 # Try base q brackets produced at the SHARED k if k differs.
 a1=pu.numerator*S//pu.denominator
 pl33=poly(argL,33)
 b1=-(-pl33.numerator*S//pl33.denominator)
 # Sharp alternating series bound proved in Lean. No 1e-37 error.
 possible_base=(Q(a1,S)<=pu and pl33<=Q(b1,S))
 # issue: base polynomial ±e is sound but does it imply ORIGINAL q bounds?
 qlo_new=Q(a1,S)**(2**k)
 qhi_new=Q(b1,S)**(2**k)
 possible_endpoint=(Q(ql,S)<=qlo_new and qhi_new<=Q(qh,S))
 if possible_base and possible_endpoint:valid+=1
 else:
  bad.append((idx,k,ku,kl,possible_base,possible_endpoint,
    str((pu-e-Q(a1,S))*S),str((Q(b1,S)-pl-e)*S),
    str((qlo_new-Q(ql,S))*S),str((Q(qh,S)-qhi_new)*S)))
 records.append(dict(idx=idx,t_num=node,t_den=S,k=k,
   a=a1,b=b1,original_qlo=ql,original_qhi=qh,
   base_valid=bool(possible_base),endpoint_valid=bool(possible_endpoint)))
print('ORIGINAL Q EXP BRACKETS CERTIFIABLE',valid,'/',len(nodes),'bad',len(bad))
for line in bad[:12]:print('BAD',line[:6])
(D/'exp_nodes_sharp.json').write_text(json.dumps({'S':S,'records':records,
  'certifiable':valid,'total':len(nodes),'bad':bad[:60]},indent=2))
