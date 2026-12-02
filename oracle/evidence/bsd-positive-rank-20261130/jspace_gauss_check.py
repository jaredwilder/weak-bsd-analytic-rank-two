"""jspace step 15: the gauss_pointwise decomposition, every factor tested.
I1 norm-form split: S(a,b) = sum_{x,y mod p} chi(x^2+y^2) e((ax+by)/p) = p*chi(a^2+b^2)  (p = 1 mod 4)
I2 CRT:   T(j,k) = A4(j,k) * S(b j, b k),  b = 4^{-1} mod n, A4 = sum over normalized residues mod 4 of e((Yj+Xk)/4)
I3 A4:    A4(j,k) = 2 i^k for j+k even (n = 1 mod 4)
I4 chi(2) = -1 for n = 5 mod 8, so p*chi(j^2+k^2)*2 i^k = -2n chi((j^2+k^2)/2) i^k
I5 product route: S(a,b) = chi(alpha) chi(beta) G^2 with alpha*beta = (a^2+b^2)/4, G^2 = p"""
import cmath
from godd_check import jac, setup
from geven_check import T


def e(x):
    return cmath.exp(2j * cmath.pi * x)


def S(p, a, b):
    return sum(jac(x * x + y * y, p) * e((a * x + b * y) / p) for x in range(p) for y in range(p))


def G(p):
    return sum(jac(x, p) * e(x / p) for x in range(p))


if __name__ == "__main__":
    for p in (5, 13, 29, 37):
        ok1 = sum(abs(S(p, a, b) - p * jac(a * a + b * b, p)) < 1e-6 for a in range(p) for b in range(p))
        g2 = G(p) ** 2
        print("I1 p=%d: %d/%d (a,b) match;  I5 G^2=%.4f%+.4fi" % (p, ok1, p * p, g2.real, g2.imag))
    for n in (5, 13, 29):
        N, Sres = setup(n)
        b = pow(4, -1, n)
        ok2 = ok3 = tot = 0
        for j in range(-8, 9):
            for k in range(-8, 9):
                if (j + k) % 2:
                    continue
                tot += 1
                A4 = sum(e((Y * j + X * k) / 4) for X in range(4) for Y in range(4)
                         if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1)
                ok3 += abs(A4 - 2 * (1j ** (k % 4))) < 1e-9
                ok2 += abs(T(N, Sres, j, k) - A4 * S(n, b * j, b * k)) < 1e-6
        print("I2 n=%d CRT %d/%d;  I3 A4=2i^k %d/%d;  I4 chi_n(2)=%d" % (n, ok2, tot, ok3, tot, jac(2, n)))
