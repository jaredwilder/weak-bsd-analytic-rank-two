"""Uniform kernel positivity across the congruent-number family y^2 = x^3 - n^2 x, n squarefree, n = 5,6,7 mod 8
(root number -1, pairwise non-isogenous: distinct conductors). Pre-registered pass line, per curve:
|f_E(1)| < 1e-8 (root number check) and f_E > 0 on every grid point of (1, 40].
Usage: python family_sign.py [nmax]
"""
import math
import sys

from kernel_sign import coeffs, kernel


def squarefree(n):
    d = 2
    while d * d <= n:
        if n % (d * d) == 0:
            return False
        d += 1
    return True


def primes_of(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    passed = failed = 0
    for n in range(5, nmax + 1):
        if n % 8 not in (5, 6, 7) or not squarefree(n):
            continue
        N = 32 * n * n if n % 2 else 16 * n * n
        bad = {p: 0 for p in set([2] + primes_of(n))}
        M = int(60 * math.sqrt(N)) + 200
        a = coeffs(-n * n, 0, bad, M)
        f1 = kernel(a, N, 1.0)
        xs = [1 + i * 0.02 for i in range(1, 1951)]
        vals = [kernel(a, N, x) for x in xs]
        neg = [x for x, v in zip(xs, vals) if v <= 0]
        ok = abs(f1) < 1e-8 and not neg
        passed += ok
        failed += not ok
        print(f"n={n:4d} N={N:7d} f(1)={f1:+.1e} min={min(vals):+.2e} neg={len(neg)}"
              + (f" first x={neg[0]:.2f}" if neg else "") + f" {'PASS' if ok else 'FAIL'}")
    print(f"FAMILY: {passed} PASS, {failed} FAIL")
