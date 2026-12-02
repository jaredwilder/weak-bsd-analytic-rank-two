#!/usr/bin/env python3
"""UNTRUSTED discovery for a shorter REAL E2605 certificate.
Every theorem must be separately kernel checked; this only optimizes K.
"""
from decimal import Decimal,localcontext,ROUND_CEILING
from fractions import Fraction
import json, csv, math, sys, time
D='/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSURE_HARNESS_20261201_1535'
S=10**35
rows=json.load(open('/root/work/shared/weakbsd-solve-gpt/FearlessGridWitness.json'))['rows']
idx=json.load(open(D+'/coarse_grid_candidate.json'))['nodes']
qnode=json.load(open(D+'/coarse_q_nodes.json'))
a={int(r['n']):int(r['an']) for r in csv.DictReader(open('/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/E2605_coefficients_100k_nonzero.csv'))}

def poly(terms,q,upper):
 if not terms:return 0
 def mul(a,b):return ((a*b+S-1)//S) if upper else (a*b//S)
 prev=terms[-1][0];v=terms[-1][1]*S
 powers=[S,q]
 def power(k):
  while len(powers)<=k:powers.append(mul(powers[-1],q))
  return powers[k]
 for n,w in reversed(terms[:-1]):
  v=mul(v,power(prev-n))+w*S;prev=n
 return mul(v,power(prev))
def assess(K):
 pos=[(n,v) for n,v in a.items() if n<=K and v>0]
 neg=[(n,-v) for n,v in a.items() if n<=K and v<0]
 pos.sort();neg.sort()
 start=time.time()
 pR=[poly(pos,qnode[i][1],False) for i in range(len(idx))]
 nL=[poly(neg,qnode[i][2],True) for i in range(len(idx))]
 # eps_i absolute linear geometric true heat tail majorant, rational upper q_hi
 with localcontext() as ctx:
  ctx.prec=80
  dS=Decimal(S)
  eps=[]
  for i in range(len(idx)-1):
   r=Decimal(qnode[i][2])/dS
   bound=Decimal(6)*(r**(K+1))*(Decimal(K+1)/(1-r)+r/(1-r)**2)
   eps.append(int((bound*dS).to_integral_value(rounding=ROUND_CEILING))+1000)
 nold=len(rows)
 cursum=0;cells=[]
 for j,(i0,i1) in enumerate(zip(idx,idx[1:])):
  ta=rows[0][0] if i0==0 else rows[i0-1][1]
  tb=rows[i1-1][1]
  l=rows[i0][4];u=rows[i1-1][5]
  fmin=pR[j+1]-nL[j]-eps[j]
  w=l if fmin>=0 else u
  d=(tb-ta)*fmin*w//(S*S)
  cursum+=d
  cells.append([ta,tb,pR[j+1],nL[j],l,u,d,eps[j]])
 return dict(K=K,total=cursum/S,eps0=eps[0]/S,eps1=eps[1]/S,eps_last=eps[-1]/S,nonzero_pos=len(pos),nonzero_neg=len(neg),elapsed=round(time.time()-start,1), cells=cells)

Ks=[int(x) for x in sys.argv[1:]] or [20000,21000,22000,23000,24000,25000,26000,28000,30000,35000]
for K in Ks:
 R=assess(K)
 print('K',K,'sum_lower',round(R['total'],5),'tail at t1=',round(R['eps0'],4),'at next=',R['eps1'],'pos',R['nonzero_pos'],'neg',R['nonzero_neg'],'elapsed',R['elapsed'],flush=True)
 if R['total']>0:
  F=D+f'/adaptive_21_K{K}_candidate.json'
  with open(F,'w') as f:json.dump(R,f,separators=(',',':'))
  print('POSITIVE_CANDIDATE_SAVED',F,flush=True)
