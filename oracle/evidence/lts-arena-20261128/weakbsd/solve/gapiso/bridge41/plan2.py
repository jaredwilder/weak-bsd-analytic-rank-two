# plan2.py - certificate plan with the Lean-provable bounds for w2(b) = int_1^inf log^2 t e^{-bt} dt.
#   upper (s = 2^j): w2 <= E(u) [A^2/u + 8 A e1/(s u^2) + 4 e1^2... ] see below, with e^{-b} <= 1/(1+u+u^2/2), u = c0 (k+1)
#   lower (X = 2^j): w2 >= (j ln2)^2 (1 - v X/8)^8 / v, v = c1 (k+1)
#   tail: sum_{k>=K} |a_k| w2_k <= (4/c0^3)/(K+1) * q^(K+1)/(1-q), q = 1/(1+c0+c0^2/2)
import mpmath as mp, sympy, sys
from fractions import Fraction as Fr
mp.mp.dps = 30
n = 41; NMAX = 800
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
    a[m] = v
c = 2*mp.pi/mp.sqrt(53792)
c0 = Fr(2709, 100000); c1 = Fr(2710, 100000)
assert mp.mpf(c0.numerator)/c0.denominator <= c <= mp.mpf(c1.numerator)/c1.denominator
LN2U = Fr(6931471808, 10**10); LN2L = Fr(6931471803, 10**10)
E1 = Fr(3, 8)  # e^{-1} <= 3/8
def Ub(k, j):
    u = c0*(k+1); s = Fr(2)**j
    A = j*LN2U - 1 + 1/s
    q = 1/(1+u+u*u/2)
    return q*(A*A/u + 8*A*E1/(s*u*u) + 4/(s*s*u**3))
def Lb(k, j):
    v = c1*(k+1); X = Fr(2)**j
    if v*X > 8: return None
    return (j*LN2L)**2*(1 - v*X/8)**8/v
def w2(b): return mp.quad(lambda t: mp.log(t)**2*mp.exp(-b*t), [1, 10, 100, mp.inf])
K = int(sys.argv[1]); lo = Fr(sys.argv[2])
nlow = int(sys.argv[3])  # lower-bound the first nlow positive terms
head = Fr(0); plan = []
posseen = 0
for k in range(K):
    ak = a[k+1]
    if ak < 0:
        j, U = min(((j, Ub(k, j)) for j in range(0, 12)), key=lambda t: t[1])
        head += ak*U; plan.append((k, ak, 'U', j, U))
    elif ak > 0 and posseen < nlow:
        posseen += 1
        cands = [(j, Lb(k, j)) for j in range(0, 12) if Lb(k, j) is not None]
        j, L = max(cands, key=lambda t: t[1])
        if L > 0:
            head += ak*L; plan.append((k, ak, 'L', j, L))
q = 1/(1+c0+c0*c0/2)
T = (4/c0**3)/(K+1)*q**(K+1)/(1-q)
print("K", K, "head_lb", float(head), "T", float(T), "lo", float(lo), "OK", T < lo <= head)
print("nU", sum(1 for p in plan if p[2]=='U'), "nL", sum(1 for p in plan if p[2]=='L'))
# quality check of the bounds on a few k
for k in (0, 4, 8, 20, 100, 200):
    b = c*(k+1)
    print(k, "true", float(w2(b)), "Ub", float(min(Ub(k, j) for j in range(12))), "Lb", float(max([x for x in (Lb(k, j) for j in range(12)) if x] or [0])))
import json
json.dump({"K": K, "lo": str(lo), "a": a[:K+2], "plan": [(k, ak, t, j, str(v)) for k, ak, t, j, v in plan]}, open("plan2.json", "w"))
