#!/usr/bin/env python3
"""Optimize true K=25000 two-regime E2605 grid by exact-integer dynamic
programming. Early t in [1,original node52] uses eps=10000; late
20 coarse cells use eps=1/10000. Pure discovery: generated data must
be PROVED by Lean, never accepted as an axiom.
"""
from pathlib import Path
from fractions import Fraction as Q
import json,time,hashlib
ROOT=Path('/root/work/shared/weakbsd-solve-gpt')
D=ROOT/'GPT6_BSD_HARNESS_20261201_1555'
K=25000
S=10**35
g={}
exec((ROOT/'Fearless2605Interval.py').read_text().split('T=S;pl,pu')[0],g)
pos=[(n,v) for n,v in g['pos'] if n<=K]
neg=[(n,v) for n,v in g['neg'] if n<=K]
source=json.loads((ROOT/'FearlessGridWitness.json').read_text())['rows']
late=json.loads((D/'HYBRID_25K_CANDIDATE.json').read_text())['panels'][52:]
assert len(late)==20
T=[source[0][0]]+[source[i][1] for i in range(52)]
L=[source[i][4] for i in range(52)]+[None]
U=[None]+[source[i][5] for i in range(52)]
t0=time.monotonic()
P=[None]*53;N=[None]*53
for i in range(53):
    x=Q(T[i],S)
    qpl=g['expneg'](g['cu']*x)[0]
    qnu=g['expneg'](g['cl']*x)[1]
    P[i]=g['poly'](pos,qpl,False)
    N[i]=g['poly'](neg,qnu,True)
def candidate(i,j):
    assert i<j<=52
    delta=T[j]-T[i]
    f=P[j]-N[i]-10000*S
    w=L[i] if f>=0 else U[j]
    return (delta*f*w)//(S*S)
E=[[None]*53 for _ in range(53)]
for i in range(52):
    for j in range(i+1,53):E[i][j]=candidate(i,j)
late_total=sum(row[6] for row in late)
print('Late20_total',late_total/S,flush=True)
NEG=-10**200
best=[NEG]*53;best[0]=0
parents=[]
optimal=None
for m in range(1,53):
    cur=[NEG]*53;parent=[-1]*53
    for j in range(m,53):
        bi=-1;score=NEG
        for i in range(m-1,j):
            val=best[i]+E[i][j]
            if val>score:score=val;bi=i
        cur[j]=score;parent[j]=bi
    parents.append(parent)
    margin=cur[52]+late_total
    if m<=10 or m%5==0:print('earlySegments',m,'early',cur[52]/S,'total',margin/S,flush=True)
    if margin>0:
        optimal=(m,margin,cur[52])
        path=[52];n=52
        for depth in range(m,0,-1):
            n=parents[depth-1][n];path.append(n)
        path.reverse()
        assert path[0]==0 and path[-1]==52
        break
    best=cur
print('optimal',optimal,'earlyPath',path,'totalSegments',len(path)-1+20,'runtime',time.monotonic()-t0,flush=True)
rows=[]
for i,j in zip(path,path[1:]):
    f=P[j]-N[i]-10000*S
    d=E[i][j]
    rows.append([T[i],T[j],P[j],N[i],L[i],U[j],d])
rows+=late
payload={'status':'UNTRUSTED proposal: Lean proof required','K':K,'S':S,'eps_early':10000*S,'eps_late':S//10000,'early_original_indices':path,'early_segments':len(path)-1,'late_segments':20,'cells':rows,'integer_positive_margin':sum(v[6] for v in rows),'margin_real_approx':round(sum(v[6] for v in rows)/S,9),'algorithm':'complete DP over 52 original early endpoints, max sum for each # segments'}
(D/'OPTIMIZED_25K_CANDIDATE.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
print('Saved',D/'OPTIMIZED_25K_CANDIDATE.json',flush=True)
