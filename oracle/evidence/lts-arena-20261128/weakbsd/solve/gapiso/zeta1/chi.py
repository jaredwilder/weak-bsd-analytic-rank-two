# chi on Gamma0(2) for g=eta(z)^2 eta(2z)^2 via Euclid word: chi(T)=i, chi(L)=-i, chi(-I)=1
import itertools
from math import gcd
import numpy as np
def e_of(a,b,c,d):
    e=0
    while c!=0:
        s=1 if c*d>0 else -1
        if 2*abs(d)>abs(c):
            a,b,c,d=a,b-s*a,c,d-s*c; e+=s
        else:
            a,b,c,d=a-2*s*b,b,c-2*s*d,d; e-=s
    return (e+a*b)%4
data=[]
for c in range(-40,41,2):
  for d in range(-41,42):
    if gcd(c,d)!=1: continue
    for a in range(-60,61):
      if (c!=0 and (a*d-1)%c==0) or (c==0 and a*d==1):
        b=(a*d-1)//c if c!=0 else 0
        for k in (0,1,-2,3):
          A,B=a+k*c,b+k*d
          data.append((A,B,c,d,e_of(A,B,c,d)))
        break
print(len(data))
names=['ab','bd','c2d','ac2','bc2','c2^2','b^2','c2','b','1','ad','a','d','c2bd','abc2','bdc2d']
def mons(a,b,c,d):
    h=c//2
    return [a*b,b*d,h*d,a*h,b*h,h*h,b*b,h,b,1,a*d,a,d,h*b*d,a*b*h,b*d*h*d]
M=np.array([mons(*x[:4]) for x in data])%4; y=np.array([x[4] for x in data])
n=M.shape[1]
def solve(Ms):
    for coefs in itertools.product(range(4),repeat=Ms.shape[1]):
        if np.all((Ms@np.array(coefs)-y)%4==0): return coefs
for r in range(1,5):
  for S in itertools.combinations(range(n),r):
    sol=solve(M[:,S])
    if sol: print([(names[s],c) for s,c in zip(S,sol) if c]); raise SystemExit
print("none")
# target check: gamma'=[[a,4b],[c',d]], 8|c'
