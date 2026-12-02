"""Numerical exploration only, no rigorous enclosure. Model data and coefficient
generator from FearlessScaleExperiment.py, original agent credit retained.
Reference ranks used only for scoring, never in the computed residues."""
import sys, pathlib, math,json
sys.path.insert(0,str(pathlib.Path(__file__).parent.parent))
from FearlessScaleExperiment import CURVES,coeffs

def digamma(x):
    y=0.
    while x<12:
        y-=1/x;x+=1
    z=1/x;z2=z*z
    return y+math.log(x)-z/2-z2/12+z2*z2/120-z2**3/252+z2**4/240

def residues(N,c,eps,ts,G):
    k=2*math.pi/math.sqrt(N);U=math.log(60/k);h=U/G
    fs=[[] for _ in ts]; ds=[[] for _ in ts]
    for j in range(G+1):
        u=j*h;y=math.exp(u);q=math.exp(-k*y)
        f=0.
        for an in reversed(c[1:]):f=(f+an)*q
        w=(1 if j in (0,G) else (4 if j%2 else 2))*y*f*h/3
        for i,t in enumerate(ts):
            fs[i].append(w*2*(math.cosh(t*u) if eps==1 else math.sinh(t*u)))
            ds[i].append(w*2*u*(math.sinh(t*u) if eps==1 else math.cosh(t*u)))
    ans=[]
    for t,ff,dd in zip(ts,fs,ds):
        v=math.fsum(ff);dv=math.fsum(dd)
        residue=t*(dv/v+math.log(k)-digamma(1+t))
        # Unit correction at 1: q(s)=1-2^(-s); exact derivative.
        z=math.exp(-(1+t)*math.log(2))
        unit_residue=residue+t*math.log(2)*z/(1-z)
        # Singular correction (s-1): shifts order exactly 1.
        ans.append((residue,unit_residue,residue+1))
    return ans

ts=[.1,.05,.025,.0125,.00625,-.1,-.05,-.025,-.0125,-.00625]
for name,N,a,r in CURVES:
    k=2*math.pi/math.sqrt(N);M=math.ceil(55/k)
    c,eps=coeffs(N,a,M)
    v1=residues(N,c,eps,ts,1024);v2=residues(N,c,eps,ts,2048)
    out=[]
    for t,x,y in zip(ts,v1,v2):
        out.append(dict(t=t,residue=y[0],unit_corrected=y[1],singular_corrected=y[2],
            grid_delta=abs(x[0]-y[0]),right_band=abs(y[0]-r)<=.5,
            unit_band=abs(y[1]-r)<=.5,wrong_adjacent_bands=[q for q in (r-1,r+1) if abs(y[0]-q)<=.5],
            singular_shift_band=abs(y[2]-(r+1))<=.5))
    print(json.dumps(dict(curve=name,N=N,reference_rank=r,root_sign=eps,checks=out)),flush=True)
