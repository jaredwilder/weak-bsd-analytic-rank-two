"""Numeric check of fam_kernel_FE: F(1/x) vs -(M x^2) F(M x) for the explicit chi_n kernel mod 4n, M = 32 n^2."""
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


def even(a, t, K=40):
    return sum(math.exp(-math.pi * (m + a) ** 2 * t) for m in range(-K, K + 1))


def odd(a, t, K=40):
    return sum((m + a) * math.exp(-math.pi * (m + a) ** 2 * t) for m in range(-K, K + 1))


def F(n, y):
    N = 4 * n
    s = 0.0
    for X in range(N):
        for Y in range(N):
            if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1:
                w = jac(X * X + Y * Y, n)
                if w:
                    s += w * even(Y / N, y) * odd(X / N, y)
    return s


if __name__ == "__main__":
    for n in (5, 13, 29):
        M = 2 * (4 * n) ** 2
        for x in (0.0015, 0.003, 0.006):
            lhs = F(n, 1 / x)
            rhs = -(M * x * x) * F(n, M * x)
            print(n, x, "%.6e" % lhs, "%.6e" % rhs, "ratio=%.8f" % (lhs / rhs if rhs else float("nan")))
