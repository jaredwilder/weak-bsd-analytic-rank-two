# plan3.py - tighter Lean-friendly bounds for w2(b) = int_1^inf log^2 t e^{-bt} dt.
# LOWER (staircase): cuts X_j rational increasing, L_j <= log X_j, L_0 = 0:
#   w2(b) >= (1/v) sum_j (L_j^2 - L_{j-1}^2) (1 - v X_j/N)^N   (b <= v, v X_j <= N)
#   cuts X = 2^a (1 + i/8), L = a ln2L + i/(8+i).
# UPPER (tangent at s, exact square): log t <= A + (t-1)/s, A = log s - 1 + 1/s,
#   w2(b) <= e^{-b} [A^2/b + 2A/(s b^2) + 2/(s^2 b^3)]  (s = 2^j; A <= j ln2U - 1 + 1/s)
import mpmath as mp, json, sys
from fractions import Fraction as Fr
mp.mp.dps = 30
c = 2*mp.pi/mp.sqrt(53792)
c0 = Fr(2709, 100000); c1 = Fr(2710, 100000)
LN2U = Fr(6931471808, 10**10); LN2L = Fr(6931471803, 10**10)
def w2(b): return mp.quad(lambda t: mp.log(t)**2*mp.exp(-b*t), [1, 10, 100, mp.inf])
def cuts(amax, sub):
    out = []
    for a in range(0, amax+1):
        for i in range(0, sub):
            if a == 0 and i == 0: continue
            out.append((Fr(2)**a*(1+Fr(i, sub)), a*LN2L + Fr(i, sub+i)))
    return out
def Lstair(k, amax=12, sub=8, N=16):
    v = c1*(k+1); tot = Fr(0); prev = Fr(0)
    for X, L in cuts(amax, sub):
        if v*X > N: break
        tot += (L*L - prev*prev)*(1 - v*X/N)**N
        prev = L
    return tot/v
def Utan(k, j):
    u = c0*(k+1); s = Fr(2)**j
    A = j*LN2U - 1 + 1/s
    q = 1/(1+u+u*u/2)
    return q*(A*A/u + 2*A/(s*u*u) + 2/(s*s*u**3))
for k in (0, 4, 8, 12, 20, 40, 100, 200):
    b = c*(k+1)
    U = min(Utan(k, j) for j in range(12))
    print(k, "true", float(w2(b)), "Ltan", float(Lstair(k)), "Utan", float(U), "ratioU", float(U)/float(w2(b)))
