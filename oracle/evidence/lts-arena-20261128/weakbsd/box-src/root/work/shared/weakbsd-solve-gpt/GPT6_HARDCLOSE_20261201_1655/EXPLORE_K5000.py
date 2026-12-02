#!/usr/bin/env python3
"""High-risk full numerical Feasibility K=5000, original E2605 grid.
Goal: replace 25000 original L-function CM proofs by 5000 already
kernel-verified coefficients, with fully variable rigorous exponential
series remainder. Any result here is untrusted until Lean-certified.
"""
from pathlib import Path
from fractions import Fraction as Q
import math,json,hashlib,time
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_HARDCLOSE_20261201_1655'
D.mkdir(exist_ok=True)
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
S=g['S'];K=5000
original=json.loads((ROOT/'FearlessGridWitness.json').read_text())['rows'][:448]
pos=[(n,v) for n,v in g['pos'] if n<=K]
neg=[(n,v) for n,v in g['neg'] if n<=K]
assert len(original)==448
times=[original[0][0]]+[row[1] for row in original]
p=[];n=[];qh=[]
for i,T in enumerate(times):
    t=Q(T,S)
    qlo=g['expneg'](g['cu']*t)[0]
    qhi=g['expneg'](g['cl']*t)[1]
    p.append(g['poly'](pos,qlo,False))
    n.append(g['poly'](neg,qhi,True))
    qh.append(qhi)
    if i%80==0:print('node',i,'time',float(t),flush=True)
rows=[];epslist=[];sumeps=0
for i,row in enumerate(original):
    a,b,_,_,l,u,_=row
    q=float(Q(qh[i],S))
    if q>=1: raise ValueError((i,q))
    tail=6*(q**(K+1))*((K+1)/(1-q)+q/(1-q)**2)
    if not math.isfinite(tail):raise ValueError((i,tail))
    # Overinflate the mathematical tail by 2%; epsilon floor 1e-4
    eps=max(math.ceil(tail*1.02*10**5)/10**5,0.0001)
    E=int(math.ceil(eps*S))
    f=p[i+1]-n[i]-E
    d=(b-a)*f*(l if f>=0 else u)//(S*S)
    rows.append([a,b,p[i+1],n[i],l,u,d])
    epslist.append(E);sumeps+=(b-a)*E*(u)/S**3
    if i%60==0:print('cell',i,'t',round(a/S,3),'eps',eps,'lowerd',round(d/S,3),flush=True)
tot=sum(row[6] for row in rows)
print('RESULT K',K,'ROWS',len(rows),'POS/NEG',len(pos),len(neg),'MARGIN',tot/S,'ERROR_WEIGHT_UPPER_EST',sumeps,flush=True)
assert len(rows)==len(epslist)==448
payload={'status':'UNTRUSTED numerical feasibility; for Lean must prove ALL eps series tails and all integer Horner comparisons','K':K,'S':S,'cells':rows,'eps_int':epslist,'positive_margin_scaled':tot,'positive_margin_est':tot/S,'original_indices':[i for i in range(449)],'pos_count':len(pos),'neg_count':len(neg),'coefficient_sha':hashlib.sha256(json.dumps([g['a'][i] for i in range(K+1)]).encode()).hexdigest()}
(D/'K5000_448_CANDIDATE.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
print('SHA256',hashlib.sha256((D/'K5000_448_CANDIDATE.json').read_bytes()).hexdigest(),flush=True)
