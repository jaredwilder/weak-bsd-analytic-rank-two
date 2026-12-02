#!/usr/bin/env python3
"""Mathematically rigorous rational candidates for the ACTUAL E2605
K5000 Fourier tail. Each node uses:
  r = qHi/S, q(t) <= r from EXISTING Lean real node pair.
  (r^128 <= B/1e12), (1/(1-r) <= D)
  linearTail(r,5001) <= 6 (B/1e12)^39 (5001D + D²)
  5001=39*128 + 9; r^9<=1.
All three rational inequalities independently kernel-checkable.
No floating point, all inputs from original JSON + pinned CM q.
"""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,json,time
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
data=json.loads((D/'K5000_448_CANDIDATE.json').read_text())
rows=data['cells'];S=data['S'];N=len(rows)
assert N==448 and S==10**35
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
T=[rows[0][0]]+[row[1] for row in rows]
p=[None]+[v[2] for v in rows]
nu=[v[3] for v in rows]+[None]
l=[v[4] for v in rows]+[None]
u=[None]+[v[5] for v in rows]
def ceilq(x):return -((-x.numerator)//x.denominator)
start=time.monotonic()
B=[];Den=[];qhigh=[];eps=[]
NTAIL=5001;SB=10**12
for i in range(len(T)):
    t=Q(T[i],S)
    _,qi=g['expneg'](g['cl']*t)
    assert 0<qi<S
    qhigh.append(qi)
    # pure rational exact, expensive part: 128th power 35-digit numbers
    block=ceilq(Q(qi,S)**128*SB)
    den=(S+S-qi-1)//(S-qi)
    assert Q(qi,S)**128 <= Q(block,SB)
    assert Q(1,1-Q(qi,S))<=den
    B.append(block)
    Den.append(den)
    tail=6*Q(block,SB)**39*(NTAIL*den+den*den)
    error=ceilq(tail*S)
    eps.append(error)
    assert tail<=Q(error,S)
    if i%90==0:print('node',i,'t',round(float(t),3),'qhigh',qi,'block',block,'den',den,'epsilon',round(error/S,6),'sec',round(time.monotonic()-start,1),flush=True)
rows2=[]
for i in range(N):
    f=p[i+1]-nu[i]-eps[i]
    d=(T[i+1]-T[i])*f*(l[i] if f>=0 else u[i+1])//(S*S)
    rows2.append([T[i],T[i+1],p[i+1],nu[i],l[i],u[i+1],d])
total=sum(v[6] for v in rows2)
print('RESULT EXACT_CERTIFIABLE_RATIONAL_BLOCK K',5000,'ROWS',N,'MARGIN',total/S,'vs_float',data['positive_margin_est'],'secs',time.monotonic()-start,flush=True)
payload={'status':'UNTRUSTED original-grid candidate, but all tail integers admit three direct pure Nat Lean proof obligations','K':5000,'S':S,'block_scale':SB,'block_exponent':128,'block_count':39,'epsilon_tail_N':5001,'q_high':qhigh,'B_int':B,'D_int':Den,'eps_int':eps,'cells':rows2,'positive_margin_scaled':total,'positive_margin_est':total/S}
(D/'K5000_BLOCK_448_CANDIDATE.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
print('SHA256',hashlib.sha256((D/'K5000_BLOCK_448_CANDIDATE.json').read_bytes()).hexdigest(),flush=True)
