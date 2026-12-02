"""GAP A design check: E5 (y^2=x^3-25x) weight-2 form F(t)=sum a_n exp(-2 pi n t / sqrt(N)) satisfies
F(1/t) = eps * t^2 * F(t) with N = 800, eps = -1. Also prints L(E5,1) ~ 0 and L'(E5,1) via the standard
rank-1 series. Pure python, seconds."""
import math

NMAX = 4000

def ap(p, n2):
    # a_p = p - #{(x,y) mod p : y^2 = x^3 - n2 x}
    cnt = 0
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    for x in range(p):
        cnt += sq[(x * x * x - n2 * x) % p]
    return p - cnt

def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n + 1) if s[i]]

a = [0] * (NMAX + 1); a[1] = 1
P = primes(NMAX)
apv = {p: (ap(p, 25) if p not in (2, 5) else 0) for p in P}
# multiplicative build
for n in range(2, NMAX + 1):
    m = n; p = next(q for q in P if m % q == 0); k = 0
    while m % p == 0: m //= p; k += 1
    # a_{p^k}
    if p in (2, 5):
        apk = 0
    else:
        x0, x1 = 1, apv[p]
        for _ in range(k - 1):
            x0, x1 = x1, apv[p] * x1 - p * x0
        apk = x1
    a[n] = apk * a[m]

N = 800
def F(t):
    c = 2 * math.pi / math.sqrt(N)
    return sum(a[n] * math.exp(-c * n * t) for n in range(1, NMAX + 1))

for t in (1.1, 1.3, 1.7):
    lhs = F(1 / t); rhs = t * t * F(t)
    print("t=%.2f F(1/t)=%.10f  t^2F(t)=%.10f  ratio=%.6f" % (t, lhs, rhs, lhs / rhs if rhs else float('nan')))
c = 2 * math.pi / math.sqrt(N)
Lp = 2 * sum(a[n] / n * math.exp(-c * n) * 0 for n in range(1, 2))  # placeholder
# L'(1) for eps=-1: L'(1) = 2 sum a_n/n * E1(2 pi n / sqrt N)
def E1(x):
    # exponential integral via series / continued fraction
    if x < 1:
        g = 0.5772156649015329
        s = -g - math.log(x); term = 1.0
        for k in range(1, 60):
            term *= -x / k; s -= term / k
        return s
    # continued fraction
    b = x + 1.0; cc = 1e300; d = 1 / b; h = d
    for i in range(1, 200):
        an = -i * i; b += 2; d = 1 / (an * d + b); cc = b + an / cc; de = cc * d; h *= de
        if abs(de - 1) < 1e-15: break
    return h * math.exp(-x)
Lp = 2 * sum(a[n] / n * E1(c * n) for n in range(1, NMAX + 1))
L1 = 2 * sum(a[n] / n * math.exp(-c * n) for n in range(1, NMAX + 1))
print("L(E5,1) via eps=+1 formula (should NOT be the value; eps=-1 => L(1)=0):", L1)
print("L'(E5,1) =", Lp)
