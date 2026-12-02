#!/usr/bin/env python3
"""Exact rational q-series sign checks, conditional on standard |a_n|<=n^2
and the supplied minimal model and conductor (LMFDB 990b1).
No floating point in sign/tail tests."""
from fractions import Fraction as Q
import json
from FearlessScaleExperiment import factors,trace
def coefficients(N,a,M):
    bad=dict(factors(N)); ap={}
    c=[0]*(M+1);c[1]=1
    for n in range(2,M+1):
        p,k=factors(n)[0]; q=n//p**k
        if p not in ap:ap[p]=0 if bad.get(p,0)>1 else trace(p,a)
        if q>1:c[n]=c[p**k]*c[q]
        elif k==1:c[n]=ap[p]
        elif p in bad:c[n]=ap[p]*c[n//p]
        else:c[n]=ap[p]*c[n//p]-p*c[n//(p*p)]
    return c
N=990; model=(1,-1,0,-10734,430740); M=256
a=coefficients(N,model,M)
for q in map(Q,["1/4","1/2","2/3","3/4","4/5","81/100"]):
    f=Q(0)
    for an in reversed(a[1:]):f=(f+an)*q
    m=M+1; v=1-q
    tail=q**m*(Q(m*m)/v+2*m*q/v**2+q*(1+q)/v**3)
    sign=1 if f>tail else -1 if f< -tail else 0
    print(json.dumps(dict(q=str(q),partial=float(f),tail_bound=float(tail),certified_sign=sign)))
