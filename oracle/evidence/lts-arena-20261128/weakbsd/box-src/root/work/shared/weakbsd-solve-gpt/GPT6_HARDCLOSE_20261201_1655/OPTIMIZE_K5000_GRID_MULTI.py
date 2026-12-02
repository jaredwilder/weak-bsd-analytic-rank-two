#!/usr/bin/env python3
"""Exhaustive dynamic-programming discovery: minimal # original-grid
segments achieving positive signed Mellin M3 lower certificate with
TRUE K5000 1D-CM coefficient vectors and individual analytic-tail
radii. Must kernel-verify ALL derived integer cells and tail radii.
"""
import json,time,hashlib
from pathlib import Path
D=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_HARDCLOSE_20261201_1655')
data=json.loads((D/'K5000_448_CANDIDATE.json').read_text())
rows=data['cells'];eps=data['eps_int'];S=data['S'];N=len(rows)
assert N==448
T=[rows[0][0]]+[row[1] for row in rows]
P=[None]+[row[2] for row in rows]
Neg=[row[3] for row in rows]+[None]
L=[row[4] for row in rows]+[None]
U=[None]+[row[5] for row in rows]
def candidate(i,j):
    f=P[j]-Neg[i]-eps[i]
    return (T[j]-T[i])*f*(L[i] if f>=0 else U[j])//(S*S)
start=time.monotonic()
E=[[None]*(N+1) for _ in range(N+1)]
for i in range(N):
    for j in range(i+1,N+1):E[i][j]=candidate(i,j)
print('PRECALC_SEC',time.monotonic()-start,'FINE_MARGIN',sum(rows[i][6] for i in range(N))/S,flush=True)
NEG=-10**300
best=[NEG]*(N+1);best[0]=0
parents=[]
optimal=None;endm=200
for m in range(1,endm+1):
    curr=[NEG]*(N+1);parent=[-1]*(N+1)
    for j in range(m,N+1):
        vv=best[m-1]+E[m-1][j];bi=m-1
        for i in range(m,j):
            score=best[i]+E[i][j]
            if score>vv:vv=score;bi=i
        curr[j]=vv;parent[j]=bi
    parents.append(parent)
    margin=curr[N]
    if m<=10 or m%5==0:print('PANEL_COUNT',m,'LOWER_SUM',round(margin/S,6),'ELAPSED',round(time.monotonic()-start,1),flush=True)
    if m in [100,110,120,128,140,150,170,180]:
        curpath=[N];j=N
        for k in range(m,0,-1):
            j=parents[k-1][j]
            curpath.append(j)
        curpath.reverse()
        assert curpath[0]==0 and curpath[-1]==N
        seg=[]
        for i,j in zip(curpath,curpath[1:]):
            f=P[j]-Neg[i]-eps[i];d=E[i][j]
            seg.append([T[i],T[j],P[j],Neg[i],L[i],U[j],d])
        assert sum(row[6] for row in seg)==margin
        oo={'status':'UNTRUSTED numerical K5000 discovery; all Lean proofs required',
            'K':5000,'S':S,'original_node_indices':curpath,'cells':seg,
            'eps_int':[eps[i] for i in curpath[:-1]],'margin_integer':margin,
            'margin_real_approx':margin/S,'positive_coeff_count':data['pos_count'],
            'negative_coeff_count':data['neg_count']}
        (D/f'K5000_OPTIMAL_{m:03d}_CANDIDATE.json').write_text(json.dumps(oo,separators=(',',':'))+'\n')
        print('TARGET',m,'MARGIN',margin/S,'PATH_LEN',len(curpath),'TIME',time.monotonic()-start,flush=True)
    if margin>0 and optimal is None:
        optimal=(m,margin)
        path=[N];j=N
        for k in range(m,0,-1):
            j=parents[k-1][j]
            path.append(j)
        path.reverse()
        assert path[0]==0 and path[-1]==N
        # Save first positive path, but continue optimizing larger margins.
        pass
    best=curr
if optimal is None:raise RuntimeError('No positive path within m<=200')
selected=[]
for i,j in zip(path,path[1:]):
    f=P[j]-Neg[i]-eps[i];d=E[i][j]
    selected.append([T[i],T[j],P[j],Neg[i],L[i],U[j],d])
assert len(selected)==optimal[0] and sum(row[6] for row in selected)==optimal[1]
print('WIN_MIN_PANELS',optimal[0],'MARGIN',optimal[1]/S,'PATH',path,'TIME',time.monotonic()-start,flush=True)
payload={'status':'UNTRUSTED numerical optimal grid candidate; all rational q tail and integer checks require Lean','K':5000,'S':S,'original_node_indices':path,'cells':selected,'eps_int':[eps[i] for i in path[:-1]],'margin_integer':optimal[1],'margin_real_approx':optimal[1]/S,'positive_coeff_count':data['pos_count'],'negative_coeff_count':data['neg_count']}
(D/'K5000_OPTIMAL_CANDIDATE.json').write_text(json.dumps(payload,separators=(',',':'))+'\n')
print('SHA256',hashlib.sha256((D/'K5000_OPTIMAL_CANDIDATE.json').read_bytes()).hexdigest())
