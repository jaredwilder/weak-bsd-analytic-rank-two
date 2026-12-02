#!/usr/bin/env python3
"""Exploratory only: double-precision feasibility study of interval enclosures."""
import math,time
n=2605;K=120000;c=2*math.pi/math.sqrt(32*n*n)
def sym(a,p):
 z=pow(a%p,(p-1)//2,p)
 return -1 if z==p-1 else z
A=[0]*(K+1);R=math.isqrt(K)
for x in range(-R,R+1):
 if x%2==0: continue
 for y in range(-R+(R%2),R+1,2):
  if y%2 or (x+y)%4!=1:continue
  m=x*x+y*y
  if 0<m<=K:A[m]+=x
A=[v*sym(m,5)*sym(m,521) for m,v in enumerate(A)]
terms=[(m*c,v) for m,v in enumerate(A) if v]
print('coeffs',len(terms),'c',c,flush=True)
def pn(t):
 p=0.;q=0.;threshold=50/t
 for b,v in terms:
  if b>threshold:break
  a=v*math.exp(-b*t)
  if v>0:p+=a
  else:q-=a
 return p,q
for H in (32,64,128,256,512,1024):
 start=time.monotonic()
 U=12
 h=1/H
 u0=0.;p0,n0=pn(1)
 L=Upp=0.
 segment={}
 for i in range(1,U*H+1):
  u1=i*h; p1,n1=pn(math.exp(u1))
  w0=u0**3*math.exp(u0);w1=u1**3*math.exp(u1)
  fl=p1-n0; fu=p0-n1
  lo=min(w*fv for w in (w0,w1) for fv in (fl,fu))
  hi=max(w*fv for w in (w0,w1) for fv in (fl,fu))
  L+=lo*h;Upp+=hi*h
  if i%H==0:segment[round(u1)]=(L,Upp)
  p0,n0=p1,n1;u0=u1
 print('H',H,'LO',2*L,'HI',2*Upp,'width',2*(Upp-L),
       'secs',round(time.monotonic()-start,1),
       'segments',[(k,round(v[0]*2),round(v[1]*2)) for k,v in segment.items()],flush=True)
