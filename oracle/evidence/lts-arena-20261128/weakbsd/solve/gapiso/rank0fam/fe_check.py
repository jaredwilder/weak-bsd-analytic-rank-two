"""Numeric check of the kernel FE for N (pattern of Fr13_FE): Fr(y) = (1/4N) sum c(n) exp(-pi n y / (16 N^2)),
c(n) = chi_N(n) hc(n). Reports Fr(1/x) / (M x^2 Fr(M x)), M = 32 N^2, at several x (expect a constant +-1),
plus the B-sum constant: sum_{a,b mod N} chi(a^2+b^2) psi(k(bs+at)) / chi(s^2+t^2).
Usage: python fe_check.py N"""
import cmath
import math
import sys

N = int(sys.argv[1])
QR = {(k * k) % N for k in range(1, N)}
chi = lambda n: 0 if n % N == 0 else (1 if n % N in QR else -1)


def hc_table(K):
    c = [0] * (K + 1)
    m = int(math.isqrt(K)) + 1
    for a in range(-m, m + 1):
        for b in range(-m, m + 1):
            n = a * a + b * b
            if 0 < n <= K and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                c[n] += a
    return c


K = 60000
hc = hc_table(K)
cN = [chi(n) * hc[n] for n in range(K + 1)]
M = 32 * N * N


def Fr(y):
    s = 0.0
    for n in range(1, K + 1):
        if cN[n]:
            e = -math.pi * n * y / (16 * N * N)
            if e < -700:
                break
            s += cN[n] * math.exp(e)
    return s / (4 * N)


for x in (0.003, 0.004, 0.005, 0.006):
    lhs, rhs = Fr(1 / x), M * x * x * Fr(M * x)
    print(f"x={x}: Fr(1/x)={lhs:.6e}  M x^2 Fr(Mx)={rhs:.6e}  ratio={lhs / rhs:.9f}")

psi = lambda j: cmath.exp(2j * math.pi * j / N)
for k in (1, 2, 3):
    vals = set()
    for s in range(N):
        for t in range(N):
            if (s * s + t * t) % N == 0:
                continue
            B = sum(chi(a * a + b * b) * psi(k * (b * s + a * t)) for a in range(N) for b in range(N))
            vals.add((round(B.real / chi(s * s + t * t), 6), round(B.imag, 6)))
    print("B-sum constant, k =", k, ":", vals)
