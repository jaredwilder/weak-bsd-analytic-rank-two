"""Exact integer interval certificate for the second half-Mellin moment.
Uses the lattice coefficient formula proved in E13Base and FearlessE41Twist.
All arithmetic in the enclosure uses Python integers/Fraction, no floats.
Analytic estimates (Taylor, monotonicity, tails) are classical, not Lean-checked here.
"""
from fractions import Fraction as Q
from math import isqrt
import json
S=10**30
M=1600
def ceildiv(x,y): return -((-x)//y)
def scale(q):return (q.numerator*S//q.denominator,ceildiv(q.numerator*S,q.denominator))
def mul(a,b):return (a[0]*b[0]//S,ceildiv(a[1]*b[1],S))
def div(a,n):return (a[0]//n,ceildiv(a[1],n))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def expi(x):
    k=0
    while x[1]>S//2:
        x=div(x,2);k+=1
    t=(S,S);z=t
    for j in range(1,31):
        t=div(mul(t,x),j);z=add(z,t)
    nxt=div(mul(t,x),31)
    z=(z[0],z[1]+2*nxt[1])
    for _ in range(k):z=mul(z,z)
    return z
def expneg(x):
    a,b=expi(x);return (S*S//b,ceildiv(S*S,a))
# Machin identity for pi, alternating arctan remainder.
def atan(q):
    z=sum(((-1)**k*q**(2*k+1)/ (2*k+1) for k in range(30)),Q(0))
    return z,z+q**61/61
a,b=atan(Q(1,5));d,e=atan(Q(1,239));pi=(16*a-4*e,16*b-4*d)
r=isqrt(32*S*S)
c=(scale(2*pi[0]/(41*Q(r+1,S)))[0],scale(2*pi[1]/(41*Q(r,S)))[1])
assert c[0]>27*S//1000
# a_n=chi_41(n)*hc(n), exact normalized Gaussian lattice.
res={i*i%41 for i in range(1,41)}
coeff=[0]*(M+1)
for x in range(-isqrt(M),isqrt(M)+1):
    for y in range(-isqrt(M),isqrt(M)+1):
        n=x*x+y*y
        if 0<n<=M and x%2==1 and y%2==0 and (x+y)%4==1:
            coeff[n]+=x*(0 if n%41==0 else 1 if n%41 in res else -1)
pos=[max(0,a) for a in coeff];neg=[max(0,-a) for a in coeff]
def poly(a,q):
    b=(0,0)
    for v in reversed(a): b=add(mul(b,q),(v*S,v*S))
    return b
def endpoint(i,H):
    u=scale(Q(i,H));y=expi(u);q=expneg(mul(c,y))
    return (mul(y,mul(u,u)),poly(pos,q),poly(neg,q))
H=512
L=U=0
w0,p0,n0=endpoint(0,H)
for i in range(1,7*H+1):
    w1,p1,n1=endpoint(i,H)
    # Positive/negative coefficient polynomials decrease with u, u^2*exp(u) increases.
    f0=p1[0]-n0[1];f1=p0[1]-n1[0]
    v=[w*f for w in (w0[0],w1[1]) for f in (f0,f1)]
    L+=min(v)//S;U+=ceildiv(max(v),S)
    w0,p0,n0=w1,p1,n1
L=Q(L,S*H);U=Q(U,S*H)
# uniform omitted coefficient tail via |a_n|<=n^2 and geometric ratio <= .98
assert expneg(c)[1] < 974*S//1000
assert Q(974,1000)*Q(M+2,M+1)**2<Q(98,100)
series_tail=50*(M+1)**2*Q(974,1000)**(M+1)*1100*343
# u>7 => t>1000; log(t)^2 <= t^2, |f| <= 12 exp(-.027*t).
assert expi((7*S,7*S))[0]>1000*S
assert expi((7*S,7*S))[1]<1100*S
b=Q(27,1000)
tail=12*Q(expneg((27*S,27*S))[1],S)*(Q(1000**2)/b+Q(2000)/b**2+2/b**3)
low=L-series_tail-tail;high=U+series_tail+tail
lo=low.numerator//low.denominator;hi=ceildiv(high.numerator,high.denominator)
assert lo>0
print(json.dumps({"M":M,"panels":7*H,"conductor":32*41**2,"c_lower":str(Q(c[0],S)),"c_upper":str(Q(c[1],S)),"first_30":coeff[1:31],"moment_integer_enclosure":[lo,hi],"tail_upper_1e9":ceildiv((series_tail+tail).numerator*10**9,(series_tail+tail).denominator),"arithmetic":"exact integer outward interval","lean_checked":False}))
