#!/usr/bin/env python3
"""Independent real-axis dyadic-scale numerical checks. Not interval arithmetic.
Inputs: minimal models, conductor, reference Mordell-Weil ranks from LMFDB.
All listed conductors are squarefree, so use multiplicative local factors.
Rank is used ONLY after evaluating L to label pass/fail.
"""
import math,json
CURVES=[
("11a1",11,(0,-1,1,-10,-20),0),
("37a1",37,(0,0,1,-1,0),1),
("389a1",389,(0,1,1,-2,0),2),
("5077a1",5077,(0,0,1,-7,6),3),
("234446a1",234446,(1,-1,0,-79,289),4),
]
def factors(n):
    out=[]
    p=2
    while p*p<=n:
        if n%p==0:
            k=0
            while n%p==0: n//=p;k+=1
            out.append((p,k))
        p+=1
    if n>1:out.append((n,1))
    return out
def trace(p,a):
    a1,a2,a3,a4,a6=a
    if p==2:
        return p-sum((y*y+a1*x*y+a3*y-x*x*x-a2*x*x-a4*x-a6)%p==0 for x in range(p) for y in range(p))
    squares={x*x%p for x in range(1,p)}
    total=0
    for x in range(p):
        d=((a1*x+a3)**2+4*(x*x*x+a2*x*x+a4*x+a6))%p
        total+=0 if d==0 else (1 if d in squares else -1)
    return -total
def coeffs(N,a,M):
    bad={p for p,k in factors(N)}
    assert all(k==1 for p,k in factors(N))
    ap={p:trace(p,a) for p in bad}
    eps=-math.prod(-ap[p] for p in bad)
    assert eps in (-1,1)
    c=[0]*(M+1);c[1]=1
    for n in range(2,M+1):
        p,k=factors(n)[0];q=n//p**k
        if p not in ap:ap[p]=trace(p,a)
        if q>1:c[n]=c[p**k]*c[q]
        elif k==1:c[n]=ap[p]
        elif p in bad:c[n]=ap[p]*c[n//p]
        else:c[n]=ap[p]*c[n//p]-p*c[n//(p*p)]
    return c,eps
def values(N,c,eps,ts,G):
    k=2*math.pi/math.sqrt(N); U=math.log(60/k); h=U/G
    buckets=[[] for _ in ts]
    for j in range(G+1):
        u=j*h;y=math.exp(u);q=math.exp(-k*y)
        f=0.
        for an in reversed(c[1:]):f=(f+an)*q
        w=(1 if j in (0,G) else (4 if j%2 else 2))*y*f*h/3
        for b,t in zip(buckets,ts):
            b.append(w*2*(math.cosh(t*u) if eps==1 else math.sinh(t*u)))
    return {t:math.fsum(b)*math.exp((1+t)*math.log(k)-math.lgamma(1+t)) for b,t in zip(buckets,ts)}
def main():
    ts=[.1,.05,.025,.0125,.00625]
    for name,N,a,r in CURVES:
        k=2*math.pi/math.sqrt(N);M=math.ceil(55/k)
        c,eps=coeffs(N,a,M)
        v1=values(N,c,eps,ts,1024);v2=values(N,c,eps,ts,2048)
        out=[]
        for t,half in zip(ts,ts[1:]):
            q1=v1[t]/v1[half];q2=v2[t]/v2[half]
            out.append(dict(t=t,ratio=q2,grid_delta=abs(q2-q1),
                correct_band=.75*2**r<=abs(q2)<=1.5*2**r,
                wrong_adjacent_bands=[q for q in (r-1,r+1) if q>=0 and .75*2**q<=abs(q2)<=1.5*2**q]))
        print(json.dumps(dict(curve=name,N=N,reference_rank=r,root_sign=eps,
            first_coefficients=c[1:10],terms=M,ratio_checks=out),sort_keys=True),flush=True)
if __name__=="__main__":main()
