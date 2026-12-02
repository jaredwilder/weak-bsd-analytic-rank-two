#!/usr/bin/env python3
"""Optimize integer-rational interval certificate by a provable subsampling of
ORIGINAL 618 grid nodes. This is a discovery routine, NOT a proof.
Every candidate merged cell is subsequently required to pass Lean kernel
`valid` + actual endpoint logarithm/exponential and signed Fourier receipts.
"""
import json,time,sys,os
from collections import Counter
S=10**35
rows=json.load(open('/root/work/shared/weakbsd-solve-gpt/FearlessGridWitness.json'))['rows']
assert len(rows)==617
T=[rows[0][0]]+[r[1] for r in rows]
p=[None]+[r[2] for r in rows]
n=[r[3] for r in rows]+[None]
lo=[r[4] for r in rows]+[None]
u=[None]+[r[5] for r in rows]
assert all(T[i+1]>T[i] for i in range(617))
def edge(i,j):
    assert 0<=i<j<=617
    fp=p[j]-n[i]-(S//10000)
    W=lo[i] if fp>=0 else u[j]
    return (T[j]-T[i])*fp*W//(S*S)
for i in range(617):
    a=edge(i,i+1)
    assert a>=rows[i][6],(i,a,rows[i][6])
    if i<2: print('row',i,'direct d=',a,'witness',rows[i][6])
Nmax=617
E=[[None]*(Nmax+1) for i in range(Nmax+1)]
t1=time.perf_counter()
for i in range(Nmax):
    for j in range(i+1,Nmax+1):
        E[i][j]=edge(i,j)
print('edges precomputed',round(time.perf_counter()-t1,2))
INF=10**200
prev=[-INF]*(Nmax+1);prev[0]=0
parents=[]
solutions=[]
for m in range(1,151):
    cur=[-INF]*(Nmax+1);par=[-1]*(Nmax+1)
    for j in range(m,Nmax+1):
        best=-INF; besti=-1
        for i in range(m-1,j):
            v=prev[i]+E[i][j]
            if v>best:best=v;besti=i
        cur[j]=best;par[j]=besti
    parents.append(par)
    # tail nonnegative for j>=383; we know 383 grid has Ct >= 4/5
    endings=[(cur[j],j) for j in range(383,Nmax+1)]
    best,j=max(endings)
    if m<=10 or m%10==0 or (m>=10 and m%5==0):
        print('m',m,'best',round(best/S,5),'endpoint',j,'t',round(T[j]/S,4),'time',round(time.perf_counter()-t1,1),flush=True)
    if best>0:
        print('FIRST OPTIMAL COARSE CERTIFICATE',m,'edges',j,'end',round(T[j]/S,6),'sum',round(best/S,8),flush=True)
        idx=j; path=[idx]
        for k in range(m,0,-1):
            idx=parents[k-1][idx];assert idx>=0;path.append(idx)
        path.reverse();assert path[0]==0
        assert sum(E[a][b] for a,b in zip(path,path[1:]))==best
        print('PATH:',path,flush=True)
        payload={'kind':'untrusted_adaptive_grid_discovery','scale':S,'nodes':path,'sum_int':best,'sum_real_approx':round(best/S,10),'end_time_approx':round(T[j]/S,8),'columns':['a','b','p','n','l','u','d'],'cells':[]}
        for i,j in zip(path,path[1:]):
            v=[T[i],T[j],p[j],n[i],lo[i],u[j],E[i][j]]
            payload['cells'].append(v)
        out='/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535/coarse_grid_candidate.json'
        with open(out,'w') as f:json.dump(payload,f,separators=(',',':'))
        print('SAVED',out,'total kernel proof obligations',len(payload['cells']),flush=True)
        break
    prev=cur
else:
    print('NO solution <=150 edges')
