"""Coefficient-level dual identity behind fam_kernel_FE.

G side: coefficient of e^{-pi m x}:  cG(m) = sum_{j^2+k^2=m} sum_i w_i e^{2 pi i (j Y_i + k X_i)/N} (-i k)
F side at M x (M = 2N^2): blockF(Mx) lattice term e^{-2 pi (X^2+Y^2) x} = e^{-pi m x} with m = 2(X^2+Y^2):
    cF(m) = sum_{2(X^2+Y^2)=m} w(X mod N, Y mod N) * X / N
FE <=> cG(m) = -M * cF(m) for every m.  Checked for m <= MMAX."""
import cmath
import math


def jac(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def run(n, MMAX):
    N = 4 * n
    S = [(X, Y, jac(X * X + Y * Y, n)) for X in range(N) for Y in range(N)
         if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1 and jac(X * X + Y * Y, n)]
    W = {(X, Y): w for (X, Y, w) in S}
    M = 2 * N * N
    R = int(math.isqrt(MMAX)) + 1
    cG = [0j] * (MMAX + 1)
    for j in range(-R, R + 1):
        for k in range(-R, R + 1):
            m = j * j + k * k
            if m <= MMAX and k != 0:
                ph = sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S)
                cG[m] += ph * (-1j * k)
    cF = [0.0] * (MMAX + 1)
    for X in range(-R, R + 1):
        for Y in range(-R, R + 1):
            m = 2 * (X * X + Y * Y)
            if m <= MMAX:
                cF[m] += W.get((X % N, Y % N), 0) * X / N
    bad = [m for m in range(MMAX + 1) if abs(cG[m] - (-M) * cF[m]) > 1e-6 * max(1.0, abs(M * cF[m]))]
    nz = sum(1 for m in range(MMAX + 1) if abs(cF[m]) > 1e-12)
    print("n=%d M=%d m<=%d nonzero F-coeffs=%d mismatches=%d %s" % (n, M, MMAX, nz, len(bad), bad[:8]))


if __name__ == "__main__":
    for n in (5, 13):
        run(n, 400)
