#!/usr/bin/env python3
"""Actual E2605 Heegner point attack, K=Q(sqrt(-31)).
Find CM quadratic forms [A,B,C] of discriminant -31 with A divisible
by the EXACT modular conductor N=217152800 and algebraic ideal classes
representatives [1,1,8], [7,5,2], [7,-5,2].
This is raw arithmetic CONSTRUCTION; not proof of GZK or H1=0.
"""
from pathlib import Path
from math import gcd,isqrt
import itertools,json,hashlib
D=-31
N=217152800
m2=128;m5=25;m521=521*521
moduli=[m2,m5,m521]
def roots(m): return [r for r in range(m) if (r*r-D)%m==0]
rs=[roots(m) for m in moduli]
assert len(rs[0])==4 and len(rs[1])==2 and len(rs[2])==2,rs
print('PRIME_POWER_ROOTS',list(zip(moduli,[len(v) for v in rs])),flush=True)
def crt(a,m,b,n):
    assert gcd(m,n)==1,(a,m,b,n)
    k=((b-a)*pow(m,-1,n))%n
    x=(a+m*k)%(m*n)
    assert x%m==a and x%n==b
    return x,m*n
rootsall=[]
for x,y,z in itertools.product(*rs):
  v,mod=crt(x,m2,y,m5)
  v,mod=crt(v,mod,z,m521)
  assert mod==4*N
  v=v if v<=2*N else v-mod
  assert (v*v-D)%(4*N)==0
  rootsall.append(v)
rootsall=sorted(set(rootsall),key=lambda x:abs(x))
print('NUM_HEEGNER_B0_CANDIDATES',len(rootsall))
print('SMALLEST_ROOTS',[str(x) for x in rootsall[:8]])
B0=rootsall[0]
print('ORIENTATION_ROOT',B0,'B0^2+31 divisible 4N',((B0*B0+31)%(4*N)==0))
forms=[]
for a,b in [(1,1),(7,5),(7,-5)]:
    A=N*a
    if a==1:
        B=B0
    else:
        # B congruent B0 (mod 4N), b (mod 2a); use CRT after
        # gcd(4N,2a)=2, and both prescribed residues odd.
        vals=[]
        for k in range(-4*a,4*a+1):
            t=B0+4*N*k
            if (t-b)%(2*a)==0:vals.append(t)
        assert vals,(a,b)
        B=min(vals,key=abs)
    assert (B*B-D)%(4*A)==0,(a,b,B)
    C=(B*B-D)//(4*A)
    assert B*B-4*A*C==D
    assert gcd(gcd(A,B),C)==1,(a,b,A,B,C)
    assert A>0 and C>0
    forms.append({'class_rep':[a,b,(b*b-D)//(4*a)],
                  'A':A,'B':B,'C':C,'disc':D,
                  'norm_A_factor':a,'heegner_tau':'(-B+sqrt(-31))/(2*A)'})
for f in forms:print('FORM',f,flush=True)
d=Path('/root/work/shared/weakbsd-solve-gpt/GPT6_GZK_FULLSTRIKE_20261201_1905')
data={'status':'Explicit actual Heegner CM data; does NOT prove analytic-rank collapse',
    'E2605':{'a4':-2605**2,'conductor':N,'root_sign':-1},
    'Heegner_K':{'fundamental_discriminant':D,'class_number':3,
                'split_at':[2,5,521],'quadratic_twist_conductor':208683840800,
                'twist_root_sign':1},
    'root_candidates':rootsall,'selected_orientation':B0,'forms':forms}
(d/'HEEGNER_31_CANDIDATE.json').write_text(json.dumps(data,indent=2)+'\n')
print('SHA256',hashlib.sha256((d/'HEEGNER_31_CANDIDATE.json').read_bytes()).hexdigest())
