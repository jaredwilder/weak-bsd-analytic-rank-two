from fractions import Fraction
N=217152800
forms=[(N,-26390863,801829),(7*N,-26390863,114547),(7*N,1710831537,481383311)]
def matmul(M,K):return tuple(sum(M[2*i+k]*K[2*k+j] for k in range(2)) for i in range(2) for j in range(2))
def inv(M):a,b,c,d=M;return d,-b,-c,a
def act(M,F):
 a,b,c,d=M;A,B,C=F
 return A*d*d-B*c*d+C*c*c,-2*A*b*d+B*(a*d+b*c)-2*C*a*c,A*b*b-B*a*b+C*a*a
def reduce(F):
 M=(1,0,0,1)
 for _ in range(100):
  A,B,C=F
  k=(B+A-1)//(2*A)
  if k:
   T=(1,k,0,1);F=act(T,F);M=matmul(T,M)
  A,B,C=F
  if A>C or (A==C and B<0):
   S=(0,-1,1,0);F=act(S,F);M=matmul(S,M);continue
  if -A<B<=A and A<=C:return F,M
 raise Exception(F)
for i,(A,B,C) in enumerate(forms):
 F=(N*C,-B,A//N)
 # actually discriminant unchanged? B^2-4*(N*C)*(A/N) yes
 rf,M=reduce(F)
 for j,(A1,B1,C1) in enumerate(forms):
  G=(A1,-B1,C1)
  rg,K=reduce(G)
  if rf==rg:
   H=matmul(inv(K),M);print(i,j,H,act(H,F)==G,H[2]%N)
