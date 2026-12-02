"""headn plan v2: bounds exactly as the Lean lemmas will state them.
upper  w(b) <= q(u)*((j*L2u - 1 + 2^-j)/u + (3/2)/(2^j u^2)),  q(u)=1/(1+u+u^2/2), u=m*c0 (tangent-at-2^j bound)
lower  w(b) >= j*L2l*(1-m*c1*2^j/8)^8/(m*c1)                    (logexp_weight_ge at X=2^j)
tail   T(K) = 4/c0^2 * q(c0)^(K+1) / (1-q(c0))"""
import math, json
from fractions import Fraction as F
L2u = 0.6931471808; L2l = 0.6931471803

def hc(m):
    s = 0; r = math.isqrt(m)
    for a in range(-r, r + 1):
        for b in range(-r, r + 1):
            if a*a + b*b == m and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                s += a
    return s

def jac(m, n):
    r = m % n
    return 0 if r == 0 else (1 if pow(r, (n-1)//2, n) == 1 else -1)

def q(u): return 1/(1+u+u*u/2)
def ub(u):
    return min((q(u)*((j*L2u - 1 + 2**-j)/u + 1.5/(2**j*u*u)), j) for j in range(0, 12))
def lb(v):  # v = m*c1
    return max(((j*L2l*max(0, 1-v*2**j/8)**8/v), j) for j in range(1, 12))

out = {}
for n, c0, c0t in ((29, 3830/100000, F(38, 1000)), (37, 3001/100000, F(3, 100))):
    c = math.pi/(2*math.sqrt(2)*n); c1 = c0 + 1e-5
    assert c0 <= c <= c1
    def tail(K):
        qq = q(float(c0t)); return 4/float(c0t)**2*qq**(K+1)/(1-qq)
    res = None
    for K in range(150, 500, 10):
        terms = [(m, jac(m, n)*hc(m)) for m in range(1, K+1)]
        head = 0; plan = []
        for m, a in terms:
            if a < 0:
                v, j = ub(m*c0); head += a*v; plan.append(("U", m, a, j, v))
            elif a > 0 and m*c1*2 < 8:
                v, j = lb(m*c1)
                if v > 0.05: head += a*v; plan.append(("L", m, a, j, v))
        T = tail(K)
        print(f"n={n} K={K} head_lb={head:.3f} T={T:.3f}", flush=True)
        if head - T > 4:
            res = dict(n=n, K=K, head_lb=head, T=T, c0=c0, c1=c1, c0tail=str(c0t), plan=plan); break
    out[n] = res
    print(json.dumps(res, indent=0), flush=True)
json.dump(out, open("plan2.json", "w"), indent=1)
