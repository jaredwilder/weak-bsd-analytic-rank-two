#!/usr/bin/env python3
"""Independent 100,000-term exact CM Fourier/Hecke coefficient audit vs PARI ellan."""
from math import isqrt
from subprocess import run
from hashlib import sha256
from json import dumps
N=100000
base=[0]*(N+1)
R=isqrt(N)
for x in range(-R,R+1):
 if x%2==0:continue
 for y in range(-R,R+1):
  if y%2:continue
  k=x*x+y*y
  if k<=N and (x+y)%4==1:base[k]+=x

def leg(a,p):
 v=pow(a%p,(p-1)//2,p)
 return (v if v!=p-1 else -1)
for n in range(1,N+1):base[n]*=leg(n,5)*leg(n,521)
prog=f'E=ellinit([0,0,0,-6786025,0]); v=ellan(E,{N});for(n=1,{N},print(v[n]))\n'
r=run(['gp','-q'],input=prog,text=True,capture_output=True,check=True)
vals=r.stdout.splitlines()
assert len(vals)==N,(len(vals),r.stderr[:300])
errors=[]
for i,t in enumerate(vals,1):
 g=int(t)
 if base[i]!=g:
  errors.append((i,base[i],g))
  if len(errors)>=50:break
print('n',N,'mismatch_count',len(errors),'examples',errors)
print('cm_sha256',sha256(dumps(base,separators=(',',':')).encode()).hexdigest())
print('GP_output_sha256',sha256(r.stdout.encode()).hexdigest())
assert not errors
