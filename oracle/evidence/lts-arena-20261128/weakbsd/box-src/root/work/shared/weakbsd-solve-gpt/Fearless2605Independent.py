"""Independent certified lower bound using termwise tangent envelopes.
Exact rational arithmetic; not a Lean proof. Uses the same classical
coefficient identity, but no grid evaluation of the signed heat series.
"""
from fractions import Fraction as Q
from math import isqrt
# Use exact elementary function enclosure routines only, not the earlier grid.
ns={}
exec(open('Fearless2605Interval.py').read().split('def legendre')[0],ns)
cl,cu,S,expneg,L2,U2=[ns[k] for k in ('cl','cu','S','expneg','L2','U2')]
K=30000
# Independent coefficient generation from the representation condition:
# odd x with x^2 <= n; y even, x+y = 1 mod4; Jacobi symbol via binary reciprocity.
def jacobi(a,n):
    a%=n; s=1
    while a:
        while a%2==0:
            a//=2
            if n%8 in (3,5):s=-s
        a,n=n,a
        if a%4==n%4==3:s=-s
        a%=n
    return s if n==1 else 0
coef=[]
for n in range(1,K+1):
    v=0
    if n%4==1:
        for x in range(-isqrt(n),isqrt(n)+1):
            if x%2==0:continue
            y=isqrt(n-x*x)
            if y*y!=n-x*x or y%2:continue
            v+=sum(x for yy in ({0} if y==0 else {-y,y}) if (x+yy)%4==1)
    coef.append(v*jacobi(n,2605))
assert coef[0]==1
# leading coefficient lower bound: exact integral of exp on dyadic intervals
low=Q(0)
for j in range(18):
    a,b=2**j,2**(j+1)
    ea,_=expneg(cu*a);_,eb=expneg(cl*b)
    low+=Q(max(0,ea-eb),S)*(j*L2)**3/cu
# upper bound for negative terms: log(t)<=A+(t-1)/s, A=log(s)-1+1/s,
# integral of each power (t-1)^k against exp(-bt) equals exp(-b)k!/b^(k+1).
neg=Q(0)
for n,v in enumerate(coef,1):
    if v>=0:continue
    b=cl*n
    _,e=expneg(b)
    bounds=[]
    for j in range(13):
        s=2**j;A=j*U2-1+Q(1,s)
        bounds.append(A**3/b+3*A*A/(s*b*b)+6*A/(s*s*b**3)+6/(s**3*b**4))
    # round each contribution up before summing, avoiding huge denominators
    z=(-v)*Q(e,S)*min(bounds)
    neg+=Q(-((-z.numerator*10**10)//z.denominator),10**10)
_,e=expneg(cl*(K+1));_,q=expneg(cl)
# log(t)<=t-1; |a_n|<=n²; n>=K+1, 1/n² <=1/(K+1)²
tail=6*Q(e,S)/(cl**4*(K+1)**2*(1-Q(q,S)))
margin=low-neg-tail
assert margin>0
print("first coefficient lower bound:",low.numerator//low.denominator)
print("negative terms upper bound:",-((-neg.numerator)//neg.denominator))
print("tail upper bound:",-((-tail.numerator)//tail.denominator))
print("half third moment lower bound:",margin.numerator//margin.denominator)
print("full third moment lower bound:",(2*margin).numerator//(2*margin).denominator)
