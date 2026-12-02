"""Rigorous rational interval computation, no floating point in decisions.
Classical analytic identities: coefficients = CM lattice with Jacobi twist;
FE sign -1 at explicit scale; |a_n|<=n^2. Lean proves these prerequisites.
This arithmetic replay is not a Lean kernel proof of the numerical inequality.
"""
from fractions import Fraction as Q
from math import isqrt
import hashlib,json
S=10**35
K=100000
# Bounds follow from 3.1415926 < pi < 3.1415927 and rational squaring.
cl=Q(4263803,10**10)  # .0004263803
cu=Q(4263804,10**10)
N=32*2605**2
assert cl**2*N < (2*Q(31415926,10**7))**2
assert (2*Q(31415927,10**7))**2 < cu**2*N
def fl(x): return x.numerator*S//x.denominator
def ce(x): return -((-x.numerator*S)//x.denominator)
def mullo(a,b): return a*b//S
def mulhi(a,b): return (a*b+S-1)//S
def expneg(x):
    assert x>=0
    k=0
    while x>1:x/=2;k+=1
    t=Q(1);v=t
    for j in range(1,34):
        t=-t*x/j;v+=t
        if j==32:u=v
    assert 0<v<=u<=1
    l,h=fl(v),ce(u)
    for _ in range(k):l,h=mullo(l,l),mulhi(h,h)
    return l,h
def logsmall(x):
    assert 1<=x<=2
    z=(x-1)/(x+1);z2=z*z
    t=z;v=Q(0)
    for j in range(24):
        v+=2*t/(2*j+1);t*=z2
    return v,v+2*t/(49*(1-z2))
L2,U2=logsmall(Q(2))
def logbound(t):
    assert t>=1
    k=0
    while t>=2:t/=2;k+=1
    l,h=logsmall(t)
    return fl(l+k*L2),ce(h+k*U2)
def legendre(a,p):
    z=pow(a%p,(p-1)//2,p);return -1 if z==p-1 else z
a=[0]*(K+1);R=isqrt(K)
for x in range(-R,R+1):
    if x%2==0:continue
    for y in range(-R+(R%2),R+1,2):
        if (x+y)%4!=1:continue
        n=x*x+y*y
        if 0<n<=K:a[n]+=x
for n in range(1,K+1):
    a[n]*=legendre(n,5)*legendre(n,521)
    assert abs(a[n])<=n*n
assert a[1]==1
pos=[(n,v) for n,v in enumerate(a) if v>0]
neg=[(n,-v) for n,v in enumerate(a) if v<0]
# Descending Horner evaluation for nonnegative-coefficient polynomials.
def poly(terms,q,upper):
    mul=mulhi if upper else mullo
    prev=terms[-1][0];v=terms[-1][1]*S
    powers=[S,q]
    def power(k):
        while len(powers)<=k:powers.append(mul(powers[-1],q))
        return powers[k]
    for n,w in reversed(terms[:-1]):
        v=mul(v,power(prev-n))+w*S;prev=n
    return mul(v,power(prev))
def evalnode(T):
    t=Q(T,S)
    ql,_=expneg(cu*t);_,qh=expneg(cl*t)
    pl,pu=poly(pos,ql,False),poly(pos,qh,True)
    nl,nu=poly(neg,ql,False),poly(neg,qh,True)
    ll,lu=logbound(t)
    return pl,pu,nl,nu,mullo(mullo(ll,ll),ll),mulhi(mulhi(lu,lu),lu)
# Uniform tail bound: sum_{n>K} n² q^n, q <= exp(-cl).
_,qh=expneg(cl)
q=Q(qh,S)
_,qlarge=expneg(cl*(K+1))
tail=Q(qlarge,S)*((K+1)**2/(1-q)+2*(K+1)*q/(1-q)**2+q*(1+q)/(1-q)**3)
assert tail < Q(1,10000), tail
eps=S//10000
rows=[]
T=S;pl,pu,nl,nu,ll,lu=evalnode(T)
low=0;high=0;count=0
while T<200000*S:
    T1=T*51//50
    pl1,pu1,nl1,nu1,ll1,lu1=evalnode(T1)
    fmin=pl1-nu-eps;fmax=pu-nl1+eps
    d=mullo(T1-T,mullo(fmin,ll if fmin>=0 else lu1))
    rows.append([T,T1,pl1,nu,ll,lu1,d])
    low+=d
    high+=mulhi(T1-T,mulhi(fmax,lu1 if fmax>=0 else ll))
    T,pl,pu,nl,nu,ll,lu=T1,pl1,pu1,nl1,nu1,ll1,lu1
    count+=1
# At t>=T, q<=1/2 gives sum n² q^n <=12q.
t=Q(T,S)
_,qe=expneg(cl*t)
assert 2*qe<S
tailT=12*Q(qe,S)*(t**3/cl+3*t**2/cl**2+6*t/cl**3+6/cl**4)
low-=S;high+=S
assert low>0
result={'K':K,'nodes':count+1,'scale_interval':[str(cl),str(cu)],'uniform_series_tail_upper':str(Q(ce(tail),S)),
        'tail_integral_upper':str(Q(ce(tailT),S)), 'half_M3_integer_enclosure':[low//S,-((-high)//S)],
        'full_M3_integer_enclosure':[2*low//S,-((-2*high)//S)], 'coefficient_sha256':hashlib.sha256(json.dumps(a,separators=(',',':')).encode()).hexdigest()}
result['kernel_uniform_tail']='1/10000';result['kernel_remote_tail']='1';print(json.dumps(result,indent=2));open('FearlessGridWitness.json','w').write(json.dumps({'S':S,'rows':rows},separators=(',',':'))+'\n')
