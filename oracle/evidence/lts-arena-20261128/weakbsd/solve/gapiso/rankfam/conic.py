"""2-cover search via conic parametrization for y^2 = x^3 - p^2 x.
Class (d1,d2): d1 A^2 - d2 B^2 = p a^2 (conic, parametrized from a small point), then require
d1 A^2 + p a^2 = d3 C^2. Usage: python conic.py p M "d1:d2,..." ; prints first point per class."""
import sys
from math import gcd, isqrt
from fractions import Fraction as F

p = int(sys.argv[1]); M = int(sys.argv[2])
want = [tuple(int(t) for t in c.split(":")) for c in sys.argv[3].split(",")]


def sqfree(n):
    s = -1 if n < 0 else 1
    n = abs(n); r = 1
    for q in (2, p):
        while n % (q * q) == 0:
            n //= q * q
        if n % q == 0:
            r *= q; n //= q
    return s * r


def issq(n):
    return n >= 0 and isqrt(n) ** 2 == n


for (d1, d2) in want:
    d3 = sqfree(d1 * d2)
    coef = (d1, -d2, -p)
    Qf = lambda v: coef[0] * v[0] ** 2 + coef[1] * v[1] ** 2 + coef[2] * v[2] ** 2
    Bf = lambda u, v: coef[0] * u[0] * v[0] + coef[1] * u[1] * v[1] + coef[2] * u[2] * v[2]
    P0 = None
    for a in range(1, 3000):
        for A in range(0, 3000):
            r = d1 * A * A - p * a * a
            if r % d2 == 0 and issq(r // d2):
                P0 = (A, isqrt(r // d2), a); break
        if P0:
            break
    if P0 is None:
        print((d1, d2), "no conic point found", flush=True); continue
    res = None
    planes = [lambda s, t: (s, t, 0), lambda s, t: (s, 0, t), lambda s, t: (0, s, t)]
    for pl in planes:
        for s in range(-M, M + 1):
            for t in range(1, M + 1):
                if gcd(s, t) != 1:
                    continue
                w = pl(s, t)
                q = Qf(w); b = Bf(P0, w)
                v = tuple(q * P0[i] - 2 * b * w[i] for i in range(3))
                A, a = v[0], v[2]
                if a == 0 or A == 0:
                    continue
                c = d1 * A * A + p * a * a
                if c % d3 or not issq(c // d3):
                    continue
                x = F(d1 * A * A, a * a)
                y2 = x ** 3 - p * p * x
                if issq(y2.numerator) and issq(y2.denominator) and y2 > 0:
                    res = (x, F(isqrt(y2.numerator), isqrt(y2.denominator))); break
            if res:
                break
        if res:
            break
    print((d1, d2), "P0", P0, res, flush=True)
