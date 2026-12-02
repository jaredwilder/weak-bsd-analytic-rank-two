#!/usr/bin/env python3
"""E2605 central third Mellin moment at the SELF-DUAL heat scale:
    c = 2*pi / sqrt(32*2605^2)
    M3 = 2*integral_1^infty (log t)^3 F(t) dt.
All machine arithmetic: pure Python integers/Fraction with explicitly
outward-rounded fixed point intervals. No float, no numpy, no mpmath.
The exact rational certificate is an EXTERNAL analytic certificate, not
Lean kernel checked. Its interpretation as E2605's actual canonical
elliptic L-series depends on the clean FearlessSquarefreeCoeff and
FearlessSemiprimeFE proofs. The moment's sign alone does not solve BSD.
"""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
import json,time,hashlib,sys

n=2605
K=120_000
H=int(sys.argv[1]) if len(sys.argv)>1 else 8
U=12
S=10**30
D=32*n*n
t0=time.monotonic()
def ceildiv(x,y): assert y>0;return -((-x)//y)
def lohi(q):
  q=Q(q)
  return q.numerator*S//q.denominator,ceildiv(q.numerator*S,q.denominator)
def mul(a,b):
  assert a[0]>=0 and b[0]>=0
  return a[0]*b[0]//S,ceildiv(a[1]*b[1],S)
def div(a,k):
  assert a[0]>=0 and k>0
  return a[0]//k,ceildiv(a[1],k)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def expi(x):
  """e^x, x≥0: range reduction + positive Taylor series with tail<=2*term31."""
  assert x[0]>=0 and x[1]>=0
  k=0
  while x[1]>S//2:
    x=div(x,2)
    k+=1
  term=(S,S)
  result=term
  for j in range(1,31):
    term=div(mul(term,x),j)
    result=add(result,term)
  nxt=div(mul(term,x),31)
  result=(result[0], result[1]+2*nxt[1])
  for _ in range(k):
    result=mul(result,result)
  return result
def expneg(x):
  a,b=expi(x)
  assert a>0
  return S*S//b, ceildiv(S*S,a)
def atan(q):
  v=sum(((-1)**k*q**(2*k+1)/(2*k+1) for k in range(30)),Q())
  return v,v+q**61/61

a,b=atan(Q(1,5));d,e=atan(Q(1,239))
pi=(16*a-4*e,16*b-4*d)
assert Q(3)<pi[0]<pi[1]<Q(22,7)
# sqrt(D) ∈ [root/S,(root+1)/S] exactly.
root=isqrt(D*S*S)
assert root*root<=D*S*S<(root+1)*(root+1)
c=(lohi(2*pi[0]*S/(root+1))[0],lohi(2*pi[1]*S/root)[1])
assert c[0] > S*42//100_000  # 0.00042
assert c[1] < S//1000

def legendre(a,p):
  r=pow(a%p,(p-1)//2,p)
  return -1 if r==p-1 else r

coeff=[0]*(K+1)
R=isqrt(K)
for x in range(-R,R+1):
  if x%2==0: continue
  for y in range(-R,R+1):
    if y%2 or (x+y)%4!=1: continue
    m=x*x+y*y
    if 0<m<=K:
      coeff[m]+=x
for m in range(1,K+1):
  if coeff[m]:
    coeff[m]*=legendre(m,5)*legendre(m,521)
assert coeff[1]==1,coeff[1]
assert all(abs(coeff[m])<=m*m for m in range(1,K+1))
nonzero=sum(bool(a) for a in coeff)
P_ind=[(i,a) for i,a in enumerate(coeff) if a>0]
N_ind=[(i,-a) for i,a in enumerate(coeff) if a<0]
assert len(P_ind)+len(N_ind)==nonzero

# Repeated rounded interval powers q^m. Compute P,N simultaneously.
def evaluate(q):
  qlo,qhi=q
  assert 0<=qlo<=qhi<S
  power=(S,S)
  Plo=Pup=Nlo=Nup=0
  for m in range(1,K+1):
    power=mul(power,q)
    a=coeff[m]
    if a>0:
      Plo+=a*power[0];Pup+=a*power[1]
    elif a<0:
      Nlo+=(-a)*power[0];Nup+=(-a)*power[1]
  # tail sum_{m>K} |a_m| q^m <= sum_{m>K} m^2 q^m.
  # ratio from m to m+1 ≤ q*((K+2)/(K+1))^2 = r <1.
  # Unlike uncertified truncation, bound is fully included in P,N uppers.
  r=Q(qhi,S)*Q((K+2)**2,(K+1)**2)
  assert r<1,(r.numerator,r.denominator)
  pt=ceildiv(power[1]*qhi,S)
  tail=Q((K+1)**2*pt)/(1-r)  # integer fixed point units
  T=ceildiv(tail.numerator,tail.denominator)
  return (Plo,Pup+T),(Nlo,Nup+T),T

w=[]
samples=[]
for i in range(U*H+1):
  u=Q(i,H)
  e=expi(lohi(u))
  q=expneg(mul(c,e))
  P,N,T=evaluate(q)
  wi=mul(lohi(u**3),e)
  samples.append((P,N))
  w.append(wi)
  if i%H==0:
    print('endpoint','u',i//H,'qUpper',round(q[1]/S,12),
          'tailScaled',T,'P',round(P[0]/S,5),
          'N',round(N[0]/S,5),flush=True)

L=Uu=0
bands=[]
for i in range(U*H):
  P0,N0=samples[i]
  P1,N1=samples[i+1]
  flow=P1[0]-N0[1]
  fup=P0[1]-N1[0]
  assert flow<=fup
  corners=[ww*ff for ww in (w[i][0],w[i+1][1]) for ff in (flow,fup)]
  a=min(corners)//S
  b=ceildiv(max(corners),S)
  assert a<=b
  L+=a
  Uu+=b
  if (i+1)%H==0:bands.append((i//H+1, Q(2*L,S*H),Q(2*Uu,S*H)))

# The remaining tail after u=12 is bounded using (log t)^3<=t^3,
# and |F(t)|<=sum m² exp(-c*m*t)<=12*exp(-b*t) for t>=160000.
# Here b=0.00042 and e^12>160000; proof conditions checked by intervals.
T_real=160000
b0=Q(42,100_000)
assert expi(lohi(12))[0] > T_real*S
qtail=expneg(lohi(b0*T_real))
# m²-series factor (1+q)/(1-q)^3 <=12 as q<1/2.
assert qtail[1]*2 < S
qtailU=Q(qtail[1],S)
outside=24*qtailU*(Q(T_real**3)/b0+
    3*Q(T_real**2)/b0**2+6*Q(T_real)/b0**3+6/b0**4)
# True M3 lies within half-moment bounds + signed tail.
lo=Q(2*L,S*H)-outside
hi=Q(2*Uu,S*H)+outside
loi=lo.numerator//lo.denominator
hii=ceildiv(hi.numerator,hi.denominator)
result={
 'curve':'y^2=x^3-2605^2*x',
 'scale':'2*pi/sqrt(32*2605^2)',
 'formal_function':'M3(c) = 2*int_1^infty log(t)^3 heat(E2605,c,t) dt',
 'double_precision_used':False,
 'python_arithmetic':'Fraction and integer outward interval only',
 'n':n,'coef_truncation_K':K,'nonzero_coeffs':nonzero,
 'H_panels_per_unit_u':H,'total_panels':U*H,
 'fixed_point_denominator':str(S),
 'c_lower':str(Q(c[0],S)),
 'c_upper':str(Q(c[1],S)),
 'total_moment_interval_integer':[loi,hii],
 'positive_lower_bound':loi>0,
 'tail_upper':str(outside),
 'bands_integer':[(i,v.numerator//v.denominator,
   ceildiv(x.numerator,x.denominator)) for i,v,x in [(k,a,b) for k,a,b in bands]],
 'LEAN_KERNEL_PROVED':False,
 'derived_from_kernel_checked_elliptic_coefficient_identities':True,
 'derivation':'w monotonic; positive/negative coefficient generating functions monotonic; rational outward exp intervals; n² geometric-series and t³*exp tails',
 'warnings':['The analytic envelope inequalities are classically justified, not yet separately Lean-kernel-checked.',
             'The explicit self-dual scale must be connected to the existing existential-scale FE certificate before concluding formal WeakBSD(E2605).',
             'The GZK low-rank implication remains a Lean hypothesis.',
             'No claim of solving unrestricted BSD.'],
 'seconds':round(time.monotonic()-t0,2)}
out=Path('/root/work/shared/weakbsd-solve-gpt/gpt6-close-20261201')
p=out/f'E2605_M3_interval_H{H}.json'
p.write_text(json.dumps(result,indent=2,default=str))
print('RESULT',json.dumps(result,indent=2,default=str),flush=True)
print('OUTPUT',p,flush=True)
