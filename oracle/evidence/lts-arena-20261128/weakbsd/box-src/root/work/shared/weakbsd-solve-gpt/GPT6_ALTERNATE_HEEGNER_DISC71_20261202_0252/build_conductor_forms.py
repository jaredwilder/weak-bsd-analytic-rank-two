#!/usr/bin/env python3
import math,json
N=217152800; D=-71
known=[(1,1,18),(2,-1,9),(2,1,9),(3,-1,6),(3,1,6),(4,-3,5),(4,3,5)]

def factor(n):
 fs={}; d=2
 while d*d<=n:
  if n%d==0:
   v=0
   while n%d==0:n//=d;v+=1
   fs[d]=v
  d+=1 if d==2 else 2
 if n>1:fs[n]=fs.get(n,0)+1
 return fs

def prime_power_roots(modp,p,e,D):
 roots=[r for r in range(p) if (r*r-D)%p==0];m=p
 for j in range(1,e):
  roots=[r+t*m for r in roots for t in range(p) if ((r+t*m)**2-D)%(m*p)==0]
  m*=p
 return roots

def mod_roots(M,D):
 items=[]
 for p,e in factor(M).items():
  rr=prime_power_roots(p**e,p,e,D)
  if not rr:return []
  items.append((p**e,rr))
 out=[(0,1)]
 for m,rs in items:
  out=[(x+M0*((r-x)*pow(M0,-1,m)%m),M0*m) for x,M0 in out for r in rs]
 return sorted({x%M0 for x,M0 in out})

def matmul(M,L):
 return (M[0]*L[0]+M[1]*L[2],M[0]*L[1]+M[1]*L[3],M[2]*L[0]+M[3]*L[2],M[2]*L[1]+M[3]*L[3])
def gauss_reduction(A,B,C):
 a,b,c=A,B,C;mat=(1,0,0,1)
 for i in range(50):
  # shift B to (-a,a] where a positive
  if b<=-a or b>a:
   t=(-a-b)//(2*a)+1
   if t==0:t=1
   mat=matmul(mat,(1,t,0,1)); a,b,c=a,b+2*a*t,a*t*t+b*t+c
   continue
  if a>c or (a==c and b<0):
   mat=matmul(mat,(0,-1,1,0));a,b,c=c,-b,a
   continue
  if a>=1 and abs(b)<=a and a<=c and (b>=0 or (b!=-a and a!=c)):
   assert b*b-4*a*c==D
   return (a,b,c),mat
  raise ValueError((a,b,c))
 raise RuntimeError('did not converge')

candidates={}
N0=2*N
for k in range(1,801):
 A=N*k;roots=mod_roots(4*A,D)
 for B in roots:
  B=B%(2*A)
  if B>A:B-=2*A
  if (B*B-D)%(4*A):continue
  C=(B*B-D)//(4*A)
  red,mat=gauss_reduction(A,B,C)
  if red not in known:
   raise RuntimeError(('Unknown reduced form',red))
  if red not in candidates:
   candidates[red]=(k,A,B,C,mat)
 if len(candidates)==7:
  print('FIRST_ALL_CLASSES_WITHOUT_ORIENTATION_BY_K=',k);break
print('COVERAGE_IGNORING_ORIENTATION',len(candidates),[(x,candidates.get(x)) for x in known])
# Fix principal oriented B0 modulo2N, then seek representative of all7
orient_roots=[]
for k in range(1,11):
 A=N*k
 for B in mod_roots(4*A,D):
  B=B%(2*A)
  if B>A:B-=2*A
  C=(B*B-D)//(4*A)
  red,mat=gauss_reduction(A,B,C)
  B0=B%(2*N)
  if red==(1,1,18) and B0 not in orient_roots:orient_roots.append(B0)
print('ORIENTED_PRINCIPAL_CANDIDATES_B0',orient_roots)
if not orient_roots:exit(1)
for B0 in orient_roots:
 found={}
 for k in range(1,801):
  A=N*k;roots=mod_roots(4*A,D)
  for B in roots:
   if (B-B0)%(2*N):continue
   B=B%(2*A)
   if B>A:B-=2*A
   C=(B*B-D)//(4*A)
   red,mat=gauss_reduction(A,B,C)
   if red not in found: found[red]=(k,A,B,C,mat)
  if len(found)==7:break
 print('ORIENTATION',B0,'COVERAGE',len(found),'BYK',k,'FORMS',[(x,found.get(x)) for x in known])
 if len(found)==7:
  with open('/root/work/shared/weakbsd-solve-gpt/GPT6_ALTERNATE_HEEGNER_DISC71_20261202_0252/CM71_conductor_candidates.json','w') as f:
   json.dump({'N':N,'D':D,'orientation':B0,'reduced_forms':known,'forms':[{'reduced':red,'k':found[red][0],'A':found[red][1],'B':found[red][2],'C':found[red][3],'SL2':found[red][4]} for red in known]},f,indent=2)
  break
