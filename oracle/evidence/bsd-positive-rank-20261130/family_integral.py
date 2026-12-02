"""The ONE number t3_r7 needs, per curve: T = int_1^inf F(x) log x dx = sum a_n E1(c n)/(c n), c = 2 pi/sqrt(N)
(exact termwise: int_1^inf e^{-a x} log x dx = E1(a)/a). Lambda'(1) = 2T. Pre-registered: T != 0 for every
squarefree n <= 150, n = 5,6,7 mod 8; report the sign (t3_r7 takes T > 0; T < 0 needs the mirrored hypothesis).
Usage: python family_integral.py [nmax]
"""
import math
import sys

from scipy.special import exp1

from family_sign import primes_of, squarefree
from kernel_sign import coeffs

if __name__ == "__main__":
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 150
    pos = neg = zero = 0
    for n in range(5, nmax + 1):
        if n % 8 not in (5, 6, 7) or not squarefree(n):
            continue
        N = 32 * n * n if n % 2 else 16 * n * n
        c = 2 * math.pi / math.sqrt(N)
        M = int(45 / c) + 50
        a = coeffs(-n * n, 0, {p: 0 for p in set([2] + primes_of(n))}, M)
        T = sum(a[k] * exp1(c * k) / (c * k) for k in range(1, M + 1) if a[k])
        tail = sum(abs(a[k]) * exp1(c * k) / (c * k) for k in range(M - 50, M + 1))
        sgn = "POS" if T > 1e-6 else ("NEG" if T < -1e-6 else "ZERO?")
        pos += sgn == "POS"
        neg += sgn == "NEG"
        zero += sgn == "ZERO?"
        print(f"n={n:4d} N={N:7d} T={T:+.6e} (last-50-terms mass {tail:.1e}) {sgn}")
    print(f"FAMILY INTEGRAL: {pos} POS, {neg} NEG, {zero} ZERO?")
