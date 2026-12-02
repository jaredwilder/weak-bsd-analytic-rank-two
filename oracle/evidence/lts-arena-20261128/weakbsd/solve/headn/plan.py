"""headn numeric plan: E_n head certificate (n=29,37). exact a_m = J(m,n)*hc(m); rigorous-style bounds as in Lean."""
import math, sys
from fractions import Fraction as F
import mpmath as mp

def hc(m):
    s = 0; r = int(math.isqrt(m))
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            if a*a + b*b == m and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                s += a
    return s

def jac(m, n):
    r = m % n
    if r == 0: return 0
    return 1 if pow(r, (n - 1)//2, n) == 1 else -1

def wub(u):  # (3/2)/(u^2(1+u+u^2/2))
    return F(3, 2) / (u*u*(1 + u + u*u/2))

for n in (29, 37):
    c = math.pi / (2*math.sqrt(2)*n)
    c0 = F(math.floor(c*1e5), 10**5); c1 = c0 + F(1, 10**5)
    # w0 lower: log X e^{-c1 X}/c1 best integer X (Lean: log X lower via log 2 etc.)
    best = max(((math.log(X)*math.exp(-float(c1)*X)/float(c1)), X) for X in range(2, 60))
    # tail closed form, upper with c0: 4/c0^2 * q^(K+1)/(1-q), q=1/(1+c0+c0^2/2)
    q = 1/(1+float(c0)+float(c0)**2/2)
    def tail(K): return 4/float(c0)**2 * q**(K+1)/(1-q)
    print(f"n={n} c={c:.7f} c0={c0} c1={c1} w0_true={float(mp.e1(c)/c):.3f} w0_lb={best[0]:.3f} X={best[1]}")
    for K in range(100, 400, 5):
        neg = [(m, jac(m, n)*hc(m)) for m in range(1, K+1) if jac(m, n)*hc(m) < 0]
        negsum = sum(-a*float(wub((m)*c0)) for m, a in neg)
        lb = best[0] - negsum
        T = tail(K)
        if T < lb - 2:
            print(f"  K={K} T={T:.3f} head_lb={lb:.3f} negs={len(neg)} negsum={negsum:.3f}")
            print("  neg", neg)
            break
sys.stdout.flush()
