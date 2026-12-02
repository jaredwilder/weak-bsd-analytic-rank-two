import math,time
n=2605; K=100000
c=2*math.pi/math.sqrt(32*n*n)
def legendre(a,p):
 z=pow(a%p,(p-1)//2,p);return -1 if z==p-1 else z
a=[0]*(K+1);R=math.isqrt(K)
for x in range(-R,R+1):
 if x%2==0: continue
 for y in range(-R+(R%2),R+1,2):
  if (x+y)%4!=1:continue
  m=x*x+y*y
  if 0<m<=K:a[m]+=x
pos=[];neg=[]
for m,v in enumerate(a):
 if m and v:
  v*=legendre(m,5)*legendre(m,521)
  if v>0:pos.append((m*c,v))
  if v<0:neg.append((m*c,-v))
def ev(t):return [math.fsum(v*math.exp(-b*t) for b,v in ts if b*t<80) for ts in (pos,neg)]
for step in [0.02,0.01,0.005,0.002]:
 t=1.;p,q=ev(t); l=h=0
 while t<200000:
  t1=t*(1+step)
  p1,q1=ev(t1)
  lo=p1-q;hi=p-q1
  L=math.log(t)**3; H=math.log(t1)**3
  l+=(t1-t)*lo*(L if lo>=0 else H)
  h+=(t1-t)*hi*(H if hi>=0 else L)
  t,p,q=t1,p1,q1
 print(step,l,h,flush=True)
 if l>0:break
