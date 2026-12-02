"""genN.py N : the chi_N Farey certificate on the 48 Gamma0(32) vertices (generalises gen41.py).
chi_N = Legendre symbol mod prime N (Euler criterion). Prints CERT or OBSTRUCTION; writes certN.json.
Control law: a certificate kills the chi_N-twisted symbol of EVERY S/U function (cusp + Eisenstein),
so a rank-0 twist (L(1) != 0) MUST print OBSTRUCTION."""
import json, sys
N=int(sys.argv[1])
from sympy import jacobi_symbol
PV=[(0,1),(1,0)]+[(1,i) for i in range(1,32)]+[(2,i) for i in (1,3,5,7,9,11,13,15)]+[(4,1),(4,3),(4,5),(4,7),(8,1),(8,3),(16,1)]
assert len(PV)==48
S=[1,0,32,40,22,44,20,35,10,46,8,34,30,43,28,37,18,47,16,36,6,42,4,39,26,45,24,38,14,41,12,33,2,31,11,7,19,15,27,23,3,29,21,13,5,25,9,17]
U=[2,0,1,33,23,42,21,36,11,46,9,35,31,41,29,38,19,47,17,37,7,44,5,40,27,45,25,39,15,43,13,34,3,32,12,8,20,16,28,24,4,30,22,14,6,26,10,18]
U2=[1,2,0,32,40,22,44,20,35,10,46,8,34,30,43,28,37,18,47,16,36,6,42,4,39,26,45,24,38,14,41,12,33,3,31,11,7,19,15,27,23,13,5,29,21,25,9,17]
def canon(c,d):
    acc=(32,32)
    for j in range(16):
        m=2*j+1; v=((m*c)%32,(m*d)%32)
        if v<acc: acc=v
    return acc
idx={p:i for i,p in enumerate(PV)}
def chi(a):
    a%=N
    if a==0: return 0
    from math import gcd
    return 0 if gcd(a,N)>1 else int(jacobi_symbol(a,N))
def path(a):
    num,den=a,N; cf=[]
    while den:
        q=num//den; cf.append(q); num,den=den,num-q*den
    convs=[]; p0,q0,p1,q1=0,1,1,0
    for q in cf:
        p0,q0,p1,q1=p1,q1,q*p1+p0,q*q1+q0; convs.append((p1,q1))
    pts=[(1,0)]+convs
    edges=[]
    for (pp,qp),(pn,qn) in zip(pts,pts[1:]):
        if pn*qp-pp*qn==-1: pp,qp=-pp,-qp
        assert pn*qp-pp*qn==1
        edges.append((pn,pp,qn,qp,idx[canon(qn%32,qp%32)]))
    assert pts[-1]==(a,N)
    return edges
paths=[path(a) if chi(a)!=0 else [] for a in range(N)]
w=[0]*48
for a in range(N):
    for e in paths[a]: w[e[4]]-=chi(a)
rows=[[u,S[u]] for u in range(48)]+[[u,U[u],U2[u]] for u in range(48)]
m,n=48,len(rows)
A=[[r.count(v) for r in rows] for v in range(m)]
H=[row[:] for row in A]; T=[[int(i==j) for j in range(n)] for i in range(n)]
def colop(j,k,f):
    for i in range(m): H[i][j]-=f*H[i][k]
    for i in range(n): T[i][j]-=f*T[i][k]
def swap(j,k):
    for M_ in (H,T):
        for r in M_: r[j],r[k]=r[k],r[j]
piv=[];c=0
for r in range(m):
    if c>=n: break
    while True:
        nz=[j for j in range(c,n) if H[r][j]!=0]
        if not nz: break
        k=min(nz,key=lambda j:abs(H[r][j])); swap(c,k)
        for j in range(c+1,n):
            if H[r][j]: colop(j,c,H[r][j]//H[r][c])
        if all(H[r][j]==0 for j in range(c+1,n)): break
    if H[r][c]!=0 if c<n else False:
        piv.append((r,c)); c+=1
y=[0]*n; res=w[:]; nonint=False
for r,cc in piv:
    if res[r]%H[r][cc]:
        nonint=True; break
    f=res[r]//H[r][cc]; y[cc]=f
    for i in range(m): res[i]-=f*H[i][cc]
if nonint or any(res):
    json.dump({"N":N,"res":[int(r) for r in res]},open(f"resK{N}.json","w")); print(f"N={N} OBSTRUCTION rank={len(piv)} nonint={nonint} |res|={sum(map(abs,res))}"); raise SystemExit(1)
x=[sum(T[i][j]*y[j] for j in range(n)) for i in range(n)]
assert all(sum(A[v][i]*x[i] for i in range(n))==w[v] for v in range(m))
print(f"N={N} CERT rank={len(piv)} max|x|={max(map(abs,x))}")
json.dump({"N":N,"w":w,"x":x,"paths":paths},open(f"certR{N}.json","w",encoding="utf-8"))
