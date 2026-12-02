"""2-cover search for points on y^2 = x^3 - p^2 x.
x = d1 A^2/a^2, x - p = d2 B^2/a^2, x + p = d3 C^2/a^2, d3 = d1 d2 / squares.
Usage: python search.py p N   -> prints first point found per class (d1,d2)."""
import sys
import numpy as np
from math import gcd, isqrt
from fractions import Fraction as F

p = int(sys.argv[1]); N = int(sys.argv[2])


def sqfree(n):
    s = -1 if n < 0 else 1
    n = abs(n); r = 1
    for q in (2, p):
        while n % (q * q) == 0:
            n //= q * q
        if n % q == 0:
            r *= q; n //= q
    assert n == 1
    return s * r


classes = []
for d1 in (1, p, -1, -p):
    for d2 in ((1, 2, p, 2 * p) if d1 > 0 else (-1, -2, -p, -2 * p)):
        classes.append((d1, d2))
if len(sys.argv) > 3:  # optional class filter "d1:d2,d1:d2"
    want = {tuple(int(t) for t in c.split(":")) for c in sys.argv[3].split(",")}
    classes = [c for c in classes if c in want]
found = {}
As = np.arange(1, N + 1, dtype=np.int64)
for (d1, d2) in classes:
    d3 = sqfree(d1 * d2)
    for a in range(1, N + 1):
        u = d1 * As * As - p * a * a  # = d2 B^2
        v = d1 * As * As + p * a * a  # = d3 C^2
        ok = (u % d2 == 0) & (v % d3 == 0)
        u2 = np.where(ok, u // d2, -1); v2 = np.where(ok, v // d3, -1)
        good = ok & (u2 > 0) & (v2 > 0)
        if not good.any():
            continue
        su = np.sqrt(np.maximum(u2, 0).astype(np.float64)).round().astype(np.int64)
        sv = np.sqrt(np.maximum(v2, 0).astype(np.float64)).round().astype(np.int64)
        hit = good & (su * su == u2) & (sv * sv == v2)
        for A in As[hit]:
            A = int(A)
            if gcd(A, a) != 1:
                continue
            x = F(d1 * A * A, a * a)
            y2 = x ** 3 - p * p * x
            yn, yd = y2.numerator, y2.denominator
            if yn > 0 and isqrt(yn) ** 2 == yn and isqrt(yd) ** 2 == yd:
                y = F(isqrt(yn), isqrt(yd))
                found[(d1, d2)] = (x, y)
                break
        if (d1, d2) in found:
            break
    print((d1, d2), found.get((d1, d2)), flush=True)
