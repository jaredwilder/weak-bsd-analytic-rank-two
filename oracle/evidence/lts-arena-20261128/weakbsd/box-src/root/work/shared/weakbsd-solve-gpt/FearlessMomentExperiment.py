#!/usr/bin/env python3
"""Exploratory sign changes in modular Mellin weight. Not rigorous root isolation."""
import math,json
from FearlessScaleExperiment import CURVES,coeffs
for name,N,a,r in CURVES:
    k=2*math.pi/math.sqrt(N); M=math.ceil(55/k)
    c,eps=coeffs(N,a,M)
    def f(u):
        q=math.exp(-k*math.exp(u))
        v=0.
        for an in reversed(c[1:]): v=(v+an)*q
        return v
    def roots(G):
        U=math.log(60/k); out=[]; prev=1e-8; v=f(prev)
        for j in range(1,G+1):
            u=U*j/G; w=f(u)
            if v*w<0:
                lo,hi=prev,u; s=v
                for _ in range(40):
                    m=(lo+hi)/2
                    if f(m)*s>0:lo=m
                    else:hi=m
                out.append((lo+hi)/2)
            v=w;prev=u
        return out
    roots1=roots(1024); roots2=roots(4096)
    p=0 if eps==1 else 1
    print(json.dumps(dict(curve=name,rank=r,parity=p,roots_coarse=roots1,roots_fine=roots2,
        observed_sign_change_bound=p+2*len(roots2),rank_equal_observed_bound=(r==p+2*len(roots2))),sort_keys=True),flush=True)
