"""Rigorous lower bound on T_n using ONLY the kernel-proved shapes:
  bracket_exp_log (t3_r17):  log u * E(u,v) <= int_u^v e^{-ax} log x <= log v * E(u,v),  E(u,v) = (e^{-au}-e^{-av})/a
  beyond X: 0 <= int_X^inf e^{-ax} log x <= e^{-aX}((X-1)/a + 1/a^2)     (log x <= x-1, same route as t3_r13)
  head-tail (t3_r16): |T - sum_{k<K} a_k I_k| <= sum_{k>=K} e^{-ck}/c^2
Per term the sign of a_k picks the bracket side that LOWERS the bound. mpmath 50 digits.
Usage: python mesh_cert.py n [K] [mesh_points] [X]
"""
import sys

import mpmath

from family_sign import primes_of
from kernel_sign import coeffs

mpmath.mp.dps = 50

if __name__ == "__main__":
    n = int(sys.argv[1])
    N = 32 * n * n if n % 2 else 16 * n * n
    c = 2 * mpmath.pi / mpmath.sqrt(N)
    K = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    M = int(sys.argv[3]) if len(sys.argv) > 3 else 4000
    X = mpmath.mpf(sys.argv[4]) if len(sys.argv) > 4 else mpmath.mpf(60) / c
    a = coeffs(-n * n, 0, {p: 0 for p in set([2] + primes_of(n))}, K)
    # geometric mesh on [1, X]
    mesh = [X ** (mpmath.mpf(i) / M) for i in range(M + 1)]
    logs = [mpmath.log(u) for u in mesh]
    lo_total = mpmath.mpf(0)
    hi_total = mpmath.mpf(0)
    for k in range(1, K):
        if a[k] == 0:
            continue
        al = c * k
        ex = [mpmath.exp(-al * u) for u in mesh]
        Ilo = mpmath.fsum(logs[i] * (ex[i] - ex[i + 1]) / al for i in range(M))
        Ihi = mpmath.fsum(logs[i + 1] * (ex[i] - ex[i + 1]) / al for i in range(M))
        Ihi += mpmath.exp(-al * X) * ((X - 1) / al + 1 / al ** 2)
        if a[k] > 0:
            lo_total += a[k] * Ilo
            hi_total += a[k] * Ihi
        else:
            lo_total += a[k] * Ihi
            hi_total += a[k] * Ilo
    tail = mpmath.exp(-c * K) / (c ** 2 * (1 - mpmath.exp(-c)))
    lo, hi = lo_total - tail, hi_total + tail
    print(f"n={n} N={N} K={K} mesh={M} X={mpmath.nstr(X, 6)}")
    print(f"T_n in [{mpmath.nstr(lo, 12)}, {mpmath.nstr(hi, 12)}]  (tail {mpmath.nstr(tail, 3)})")
    print("VERDICT:", "T_n > 0 CERTIFIED (kernel-shaped)" if lo > 0 else "NOT CERTIFIED - refine mesh")
