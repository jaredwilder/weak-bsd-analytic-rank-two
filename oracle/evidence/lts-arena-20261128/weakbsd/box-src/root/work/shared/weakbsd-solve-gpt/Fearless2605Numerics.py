"""Exploratory floating point calculation only; not a certified interval."""
import math
n=2605
K=100000
c=2*math.pi/math.sqrt(32*n*n)
def legendre(a,p):
    z=pow(a%p,(p-1)//2,p)
    return -1 if z==p-1 else z
a=[0]*(K+1)
R=math.isqrt(K)
for x in range(-R,R+1):
    if x%2==0: continue
    for y in range(-R+(R%2),R+1,2):
        if y%2 or (x+y)%4!=1: continue
        m=x*x+y*y
        if 0<m<=K: a[m]+=x
terms=[(m*c,v*legendre(m,5)*legendre(m,521)) for m,v in enumerate(a) if v and m]
terms=[(b,v) for b,v in terms if v]
def calc(N):
    U=math.log(120000)
    h=U/N
    sums=[[],[]]
    for i in range(N+1):
        u=i*h; t=math.exp(u)
        f=math.fsum(v*math.exp(-b*t) for b,v in terms if b*t<740)
        w=1 if i in (0,N) else 4 if i%2 else 2
        sums[0].append(w*t*u*f)
        sums[1].append(w*t*u**3*f)
    return [2*h/3*math.fsum(s) for s in sums]
print("NOT CERTIFIED; floating point exploratory computation.")
print("scale",c,"terms",len(terms),"K",K)
for N in (256,512,1024):
    print("Simpson",N,calc(N))
