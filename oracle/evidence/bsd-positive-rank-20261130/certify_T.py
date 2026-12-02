"""Rigorous enclosure of T_n = int_1^inf F(x) log x dx = sum_k a_k E1(c k)/(c k), c = 2 pi / sqrt(N), for E_n.
Rigour: (1) Hasse-Deligne bound |a_k| <= d(k) sqrt(k) <= k for the tail; (2) for a >= 1, E1(a)/a <= e^{-a}/a^2,
so tail_K = sum_{k>K} k e^{-ck}/(ck)^2 <= sum_{k>K} e^{-ck}/(c^2 k) <= e^{-c(K+1)}/(c^2 (K+1) (1-e^{-c}));
(3) the partial sum in mpmath at 50 digits (float roundoff bound written out). Prints [lo, hi] and the verdict.
Usage: python certify_T.py n [K]
"""
import math
import sys

import mpmath

from family_sign import primes_of
from kernel_sign import coeffs

mpmath.mp.dps = 50

if __name__ == "__main__":
    n = int(sys.argv[1])
    N = 32 * n * n if n % 2 else 16 * n * n
    c = 2 * mpmath.pi / mpmath.sqrt(N)
    K = int(sys.argv[2]) if len(sys.argv) > 2 else int(60 / float(c)) + 10
    a = coeffs(-n * n, 0, {p: 0 for p in set([2] + primes_of(n))}, K)
    # sanity: Hasse bound on the coefficients actually used
    bad = [k for k in range(1, K + 1) if abs(a[k]) > k]
    S = mpmath.mpf(0)
    for k in range(1, K + 1):
        if a[k]:
            S += a[k] * mpmath.e1(c * k) / (c * k)
    assert float(c) * (K + 1) >= 1
    tail = mpmath.exp(-c * (K + 1)) / (c ** 2 * (K + 1) * (1 - mpmath.exp(-c)))
    rnd = mpmath.mpf(10) ** (-40) * K  # per-term mp roundoff, very generous
    lo, hi = S - tail - rnd, S + tail + rnd
    print(f"n={n} N={N} K={K} hasse_violations={len(bad)}")
    print(f"T in [{mpmath.nstr(lo, 20)}, {mpmath.nstr(hi, 20)}]  tail<= {mpmath.nstr(tail, 3)}")
    print("VERDICT:", "T != 0 CERTIFIED" if lo > 0 or hi < 0 else "NOT CERTIFIED")
