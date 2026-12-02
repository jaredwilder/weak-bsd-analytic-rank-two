"""Local 2-Selmer count for y^2 = x^3 - N^2 x (N odd prime): classes (d1,d2) of (x, x-N) with
d_i in +-{1,2,N,2N}, sign-compatible, 2-adically AND N-adically soluble. Brute search, receipt for GAP-R2.
Usage: python selmer_local.py N"""
import sys
from fractions import Fraction as F

N = int(sys.argv[1])


def vp(q, p):
    n, d = q.numerator, q.denominator
    v = 0
    while n % p == 0:
        n //= p; v += 1
    while d % p == 0:
        d //= p; v -= 1
    return v


def unit(q, p, mod):
    n, d = q.numerator, q.denominator
    while n % p == 0:
        n //= p
    while d % p == 0:
        d //= p
    return (n * pow(d, -1, mod)) % mod


def c2(q):
    return (vp(q, 2) % 2, unit(q, 2, 8))


def cN(q):
    return (vp(q, N) % 2, pow(unit(q, N, N), (N - 1) // 2, N) == 1)


cands = [(a, b) for a in (1, 2, N, 2 * N) for b in (1, 2, N, 2 * N)]
cands += [(-a, -b) for a in (1, 2, N, 2 * N) for b in (1, 2, N, 2 * N)]
xs = [F(s * u) * F(2) ** m for m in range(-8, 10) for u in range(1, 1 << 9, 2) for s in (1, -1)]
xs += [F(s * u) * F(N) ** m for m in range(-3, 4) for u in range(1, N * N * 3) if u % N for s in (1, -1)]
xs = [x for x in xs if x not in (0, N, -N)]


def soluble(cls, d1, d2):
    return any(cls(x) == cls(F(d1)) and cls(x - N) == cls(F(d2)) and cls(x + N) == cls(F(d1 * d2)) for x in xs)


sel = [c for c in cands if soluble(c2, *c) and soluble(cN, *c)]
print(f"N={N}: locally soluble sign-compatible classes = {len(sel)}")
print(sel)
