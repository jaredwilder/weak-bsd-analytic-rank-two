#!/usr/bin/env python3
"""Independent crosscheck of the E2605 CM representation against PARI/GP elliptic L-function coefficients."""
from math import isqrt
from subprocess import run
from hashlib import sha256
N=1000
coef=[0]*(N+1)
for x in range(-isqrt(N),isqrt(N)+1,2):
    # parity of iteration not assumed
    if x%2==0: continue
    for y in range(-isqrt(N),isqrt(N)+1):
        if y%2:continue
        n=x*x+y*y
        if 1<=n<=N and (x+y)%4==1:coef[n]+=x
def chi(a,p):
    v=pow(a%p,(p-1)//2,p)
    return -1 if v==p-1 else v
for n in range(1,N+1):coef[n]*=chi(n,5)*chi(n,521)
prog=f'E=ellinit([0,0,0,-6786025,0]); for(n=1,{N},print(ellak(E,n)))\n'
out=run(['gp','-q'],input=prog,text=True,capture_output=True,check=True).stdout.splitlines()
assert len(out)==N,(len(out),out[:4])
gp=[int(x.strip()) for x in out]
mismatch=[(n,coef[n],gp[n-1]) for n in range(1,N+1) if coef[n]!=gp[n-1]]
print('N',N,'mismatch_count',len(mismatch),'examples',mismatch[:20]);print('first_50',coef[1:51]);print('coef_checksum',sha256(','.join(map(str,coef)).encode()).hexdigest())
if mismatch:raise SystemExit(2)
