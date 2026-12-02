"""Exact integer/rational interval arithmetic; not a Lean proof of evaluation.
Uses the actual CM coefficient identity, positive Fricke law, and
|a_n| <= n^2 (or sharper linear Hasse bound)."""
from fractions import Fraction as Q
from math import isqrt
import hashlib,json
N=80755
K=802000
S=10**30
# Known rigorous rational bounds on pi, then square to bound C.
pilo=Q(314159265358979,10**14)
pihi=Q(314159265358980,10**14)
cl=Q(1375400,10**11)
cu=Q(1375500,10**11)
# Generate exact brackets without guessing digits.
den=10**25
def floor_sqrt_rat(r):
    return isqrt(r.numerator//r.denominator)
cl=Q(floor_sqrt_rat((2*pilo)**2*den**2/(32*N*N)),den)
cu=Q(floor_sqrt_rat((2*pihi)**2*den**2/(32*N*N))+1,den)
assert 0<cl<cu<1
assert cl**2*32*N*N<(2*pilo)**2
assert cu**2*32*N*N>(2*pihi)**2
def exp_poly(x,j):
    t=v=Q(1)
    for k in range(1,j+1):
        t=-t*x/k;v+=t
    return v
def fl(x):return x.numerator*S//x.denominator
def ce(x):return -((-x.numerator*S)//x.denominator)
ql,qh=fl(exp_poly(cu,9)),ce(exp_poly(cl,8))
assert 0<ql<qh<S
# coefficients from the exact Gaussian lattice: all odd x, even y,
# x+y congruent to 1 modulo 4. Group by square norm.
a=[0]*(K+1)
R=isqrt(K)
for x in range(-R,R+1):
    if x%2==0:continue
    Y=isqrt(K-x*x)
    y0=-Y+((1-x+Y)%4)
    for y in range(y0,Y+1,4):
        a[x*x+y*y]+=x
def table(p):
    z=[-1]*p;z[0]=0
    for i in range(1,p):z[i*i%p]=1
    return z
T=[(p,table(p)) for p in (5,31,521)]
for n in range(1,K+1):
    if a[n]:
        for p,t in T:a[n]*=t[n%p]
assert a[1]==1
assert all(a[n] == 0 for n in range(2,K+1,2)), "actual even coefficient must vanish"
lo=hi=S;L=U=0
checkpoints={}
q=Q(qh,S)
marks=[802000]
for n in range(1,K+1):
    lo=lo*ql//S
    hi=(hi*qh+S-1)//S
    v=a[n]
    if v>=0:
        L+=v*lo//n;U+=-((-v*hi)//n)
    else:
        L+=v*hi//n;U+=-((-v*lo)//n)
    if n in marks:
        qnext=Q((hi*qh+S-1)//S,S)
        oddnext=qnext if n%2==0 else Q((ce(qnext*q)*1),S)
        err=ce(2*oddnext/(1-q*q))
        checkpoints[n]={"lower":str(Q(2*(L-err),S)),"upper":str(Q(2*(U+err),S)),"tail":str(Q(2*err,S))}
# Kernel-clean FearlessLinearHasse.all_curves_linear_coefficient: |a_n| <= 2n,
# kernel-clean GPT6AuxTwistTail.E80755_even_coefficient_zero: a_(2m)=0,
# hence for EVEN K tail of L(E,1)/2 <= 2*q^(K+1)/(1-q^2).
q=Q(qh,S)
qnext=Q((hi*qh+S-1)//S,S)
oddnext=qnext if K%2==0 else Q(ce(qnext*q),S)
tail=2*oddnext/(1-q*q)
err=ce(tail)
L-=err;U+=err
assert L>0
result={'n':N,'K':K,'scale':S,'c_bounds':[str(cl),str(cu)],'q_integer_bounds':[ql,qh],'tail_upper_integer':err,'central_L_fixedpoint_bounds':[2*L,2*U],'central_L_decimal_enclosure':[str(Q(2*L//10**24,10**6)),str(Q(-((-2*U)//10**24),10**6))],'coefficient_sha256':hashlib.sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest()}
result['checkpoints']=checkpoints
print(json.dumps(result,indent=2))
