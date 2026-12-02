import sympy as sp
x,y,u=sp.symbols('x y u')
U=x-2; f15=x**3-15*x+22
X=y**2/(4*U**2)-1; Y=y*(-3-U**2)/(8*U**2)
e=sp.numer(sp.together(Y**2-X**3-1)); print('c15->36', sp.expand(e.subs(y,sp.sqrt(f15))))
U=x+6; f135=x**3-135*x-594
X=y**2/(4*U**2)+3; Y=y*(-27-U**2)/(8*U**2)
e=sp.numer(sp.together(Y**2-X**3+27)); print('c135->27', sp.expand(e.subs(y,sp.sqrt(f135))))
for a4,a6 in[(-15,22),(-135,-594)]:
  D=-16*(4*a4**3+27*a6**2); c4=-48*a4; print(D,sp.factorint(D),c4,sp.factorint(c4))
def chi(a,p): a%=p; return 0 if a==0 else (1 if pow(a,(p-1)//2,p)==1 else -1)
bad=0
for p in sp.primerange(5,400):
  s=[sum(chi(f(x),p) for x in range(p)) for f in (lambda x:x**3+1,lambda x:x**3-15*x+22,lambda x:x**3-135*x-594,lambda x:x**3-27)]
  if len(set(s))>1: bad+=1;print(p,s)
  if sum(chi(u**3-3*u*u+3*u,p) for u in range(p))!=sum(chi(u**3+6*u*u-3*u,p) for u in range(p)): print('id fail',p)
  if sum(chi(x**3-135*x-594,p) for x in range(p))!=chi(-3,p)*sum(chi(x**3-15*x+22,p) for x in range(p)): print('tw fail',p)
print('bad',bad)
