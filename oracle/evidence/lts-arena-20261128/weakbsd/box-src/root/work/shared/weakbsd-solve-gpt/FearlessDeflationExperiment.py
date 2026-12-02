#!/usr/bin/env python3
"""Exploratory deflation: repeated upper-tail primitives in x=u^2.
Exact low-moment vanishing is NOT inferred from cancellation in doubles.
Reference rank only scored after constructing all primitive orders."""
import json,math
from FearlessScaleExperiment import CURVES,coeffs,factors,trace
def general_coefficients(N,a,M):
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
def calculate(N,a,c,eps,G):
    lam=2*math.pi/math.sqrt(N); U=math.log(60/lam)
    h=U/G; u=[i*h for i in range(G+1)]
    p=0 if eps==1 else 1
    w=[]
    for t in u:
        y=math.exp(t);q=math.exp(-lam*y);f=0.
        for an in reversed(c[1:]):f=(f+an)*q
        w.append(y*f*t**p)
    def tail(v):
        result=[0.]*(G+1)
        for i in range(G-1,-1,-1):
            result[i]=result[i+1]+h*(v[i]+v[i+1])/2
        return result
    v=tail(w)
    out=[]
    for j in range(1,5):
        peak=max(map(abs,v)); cutoff=max(1e-10*peak,1e-15)
        out.append({"depth":j,"origin":v[0],"min":min(v),"max":max(v),
                    "sign_definite":all(x>=-cutoff for x in v) or all(x<=cutoff for x in v),
                    "negative_fraction":sum(x < -cutoff for x in v)/len(v)})
        v=tail([2*t*val for t,val in zip(u,v)])
    return out
for name,N,a,r in CURVES+[("990b1",990,(1,-1,0,-10734,430740),0)]:
    M=math.ceil(55/(2*math.pi/math.sqrt(N)))
    if N==990:c=general_coefficients(N,a,M);eps=1
    else:c,eps=coeffs(N,a,M)
    v=calculate(N,a,c,eps,2048); vv=calculate(N,a,c,eps,4096)
    print(json.dumps({"curve":name,"ref_rank":r,"parity":int(eps<0),
        "deflations":vv,"origin_grid_delta":[abs(x["origin"]-y["origin"]) for x,y in zip(v,vv)]}),flush=True)
