"""Split fam_coeff_identity into two ONE-SIDED evaluations against the Hecke coefficient of 32a.

hc(k) = sum over normalized (X odd, Y even, X+Y = 1 mod 4) reps X^2+Y^2 = k of X   (32a's q-coefficient)
F side: cF(m) (blockF at 2N^2 x, coefficient of e^{-pi m x}):  expect cF(2k) = chi_n(k) hc(k) / N, cF(odd) = 0
G side: cG(m):                                                  expect cG(k) = C_n chi_n(k) hc(k)  (one constant)
If both hold, fam_coeff_identity  <=>  C_n = -M/N ... checked numerically as the constant ratio."""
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


def normd(X, Y):
    return X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1


def run(n, KMAX):
    N = 4 * n
    S = [(X, Y, jac(X * X + Y * Y, n)) for X in range(N) for Y in range(N) if normd(X, Y) and jac(X * X + Y * Y, n)]
    W = {(X, Y): w for (X, Y, w) in S}
    R = int(math.isqrt(2 * KMAX)) + 2
    hc = [0] * (2 * KMAX + 1)
    for X in range(-R, R + 1):
        for Y in range(-R, R + 1):
            k = X * X + Y * Y
            if k <= 2 * KMAX and normd(X, Y):
                hc[k] += X
    cF = [0.0] * (2 * KMAX + 1)
    for X in range(-R, R + 1):
        for Y in range(-R, R + 1):
            m = 2 * (X * X + Y * Y)
            if m <= 2 * KMAX:
                cF[m] += W.get((X % N, Y % N), 0) * X / N
    cG = [0j] * (2 * KMAX + 1)
    for j in range(-R, R + 1):
        for k in range(-R, R + 1):
            m = j * j + k * k
            if m <= 2 * KMAX and k != 0:
                cG[m] += sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S) * (-1j * k)
    badF = [k for k in range(1, KMAX + 1) if abs(cF[2 * k] - jac(k, n) * hc[k] / N) > 1e-9]
    oddF = [m for m in range(1, 2 * KMAX + 1, 2) if abs(cF[m]) > 1e-9]
    badG = [k for k in range(1, KMAX + 1) if abs(cG[2 * k] - (-2 * N) * jac(k, n) * hc[k]) > 1e-6 * max(1, 2 * N * abs(hc[k]))]
    oddG = [m for m in range(1, 2 * KMAX + 1, 2) if abs(cG[m]) > 1e-6]
    print("n=%d F-side: cF(2k)=chi(k)hc(k)/N mismatches %d, odd-m nonzero %d | G-side: cG(2k)=-2N chi(k)hc(k) "
          "mismatches %d %s, odd-m nonzero %d" % (n, len(badF), len(oddF), len(badG), badG[:6], len(oddG)))


if __name__ == "__main__":
    for n in (5, 13):
        run(n, 150)
