# plan4.py - final plan: k=0 staircase lower bound, negatives via exp-only upper bound Ub, closed-form tail.
import sys, json
import mpmath as mp, sympy
from fractions import Fraction as Fr
mp.mp.dps = 30
n = 41; NMAX = 400
def ap(p):
    if p in (2, n): return 0
    return -sum(sympy.jacobi_symbol((x**3 - n*n*x) % p, p) for x in range(p))
apc = {p: ap(p) for p in sympy.primerange(2, NMAX+1)}
a = [0]*(NMAX+1); a[1] = 1
for m in range(2, NMAX+1):
    v = 1
    for p, e in sympy.factorint(m).items():
        if p in (2, n): v = 0; break
        A = [1, apc[p]]
        for i in range(2, e+1): A.append(apc[p]*A[-1] - p*A[-2])
        v *= A[e]
    a[m] = int(v)
c = 2*mp.pi/mp.sqrt(53792)
c0 = Fr(2709, 100000); c1 = Fr(2710, 100000)
assert mp.mpf(c0.numerator)/c0.denominator <= c <= mp.mpf(c1.numerator)/c1.denominator
LN2U = Fr(6931471808, 10**10); LN2L = Fr(6931471803, 10**10)
E1 = Fr(3, 8)
def Ub(k, j):
    u = c0*(k+1); s = Fr(2)**j
    A = j*LN2U - 1 + 1/s
    q = 1/(1+u+u*u/2)
    return q*(A*A/u + 8*A*E1/(s*u*u) + 4/(s*s*u**3))
def cuts(amax, sub):
    out = []
    for A_ in range(0, amax+1):
        for i in range(0, sub):
            if A_ == 0 and i == 0: continue
            out.append((Fr(2)**A_*(1+Fr(i, sub)), A_*LN2L + Fr(i, sub+i)))
    return out
def Lstair(k, amax, sub, N):
    v = c1*(k+1); tot = Fr(0); prev = Fr(0); used = []
    for X, L in cuts(amax, sub):
        if v*X > N: break
        tot += (L*L - prev*prev)*(1 - v*X/N)**N; prev = L; used.append((X, L))
    return tot/v, used
K = int(sys.argv[1]); sub = int(sys.argv[2]); N = int(sys.argv[3])
L0, used = Lstair(0, 14, sub, N)
head = L0; neg = []
for k in range(1, K):
    ak = a[k+1]
    if ak < 0:
        j, U = min(((j, Ub(k, j)) for j in range(0, 12)), key=lambda t: t[1])
        head += ak*U; neg.append((k, ak, j, U))
q = 1/(1+c0+c0*c0/2)
T = (4/c0**3)/(K+1)*q**(K+1)/(1-q)
print("L0", float(L0), "ncuts", len(used), "maxX", float(used[-1][0]), "nneg", len(neg), "head_lb", float(head), "T", float(T))
print("neg", [(k, ak, j, round(float(U), 6)) for k, ak, j, U in neg])
json.dump({"K": K, "sub": sub, "N": N, "a": a[:K+2], "neg": [(k, ak, j) for k, ak, j, U in neg],
           "cuts": [(str(X), str(L)) for X, L in used]}, open("plan4.json", "w", encoding="utf-8"))
