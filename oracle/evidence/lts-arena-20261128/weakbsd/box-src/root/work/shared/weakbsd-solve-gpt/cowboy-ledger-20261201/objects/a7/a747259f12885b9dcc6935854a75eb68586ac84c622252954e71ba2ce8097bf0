#!/usr/bin/env python3
"""Independent central log-residue numerical test on five curves.
Uses conductor, model, Euler coefficients and functional equation sign.
REFERENCE RANK is read only after the computed log-residue ratio.
Double precision Simpson, not rigorous interval arithmetic.
"""
import math,json,sys
sys.path.insert(0,"/root/work/shared/weakbsd-solve-gpt")
from FearlessScaleExperiment import CURVES, coeffs

def digamma_one_plus(t):
    # Euler harmonic representation with Euler--Maclaurin tail to 1/N^3.
    gamma = 0.57721566490153286060651209
    nmax = 100000
    part = math.fsum(t / (n * (n + t)) for n in range(1, nmax + 1))
    tail = math.log1p(t/nmax) - t/(2*nmax*(nmax+t))
    return -gamma + part + tail

def logresidues(N, c, eps, ts, grid):
    k=2*math.pi/math.sqrt(N)
    U=math.log(60/k)
    h=U/grid
    integral=[[] for _ in ts]
    deriv=[[] for _ in ts]
    for j in range(grid+1):
        u=j*h
        y=math.exp(u)
        q=math.exp(-k*y)
        f=0.
        for an in reversed(c[1:]):
            f=(f+an)*q
        wt=(1 if j in (0,grid) else (4 if j%2 else 2))*y*f*h/3
        for t,alist,blist in zip(ts,integral,deriv):
            if eps==1:
                alist.append(wt*2*math.cosh(t*u))
                blist.append(wt*2*u*math.sinh(t*u))
            else:
                alist.append(wt*2*math.sinh(t*u))
                blist.append(wt*2*u*math.cosh(t*u))
    out=[]
    for t,alist,blist in zip(ts,integral,deriv):
        a,b=math.fsum(alist),math.fsum(blist)
        psi=digamma_one_plus(t)
        order_est=t*(math.log(k)-psi+b/a)
        out.append(order_est)
    return out

def main():
    ts=[.1,.05,.025,.0125,.00625]
    for name,N,model,reference_rank in CURVES:
        k=2*math.pi/math.sqrt(N)
        M=math.ceil(55/k)
        a,eps=coeffs(N,model,M)
        coarse=logresidues(N,a,eps,ts,1024)
        fine=logresidues(N,a,eps,ts,2048)
        row={"curve":name,"N":N,"root_sign":eps,"rank_scoring_only":reference_rank,
             "test":"t * Lprime(1+t)/L(1+t) via independent Mellin integrals",
             "grid_sizes":[1024,2048], "truncation_M":M,
             "estimates":[{"t":t,"residue":r,"grid_delta":abs(r-rc),
                           "deviation_from_rank":r-reference_rank}
                     for t,r,rc in zip(ts,fine,coarse)]}
        print(json.dumps(row,sort_keys=True), flush=True)

if __name__=="__main__": main()
