"""Pointwise finite dual identity behind fam_kernel_FE, checked numerically.

G side (blockG_lattice): coefficient of e^{-pi(j^2+k^2)x} at lattice point (j,k):
    g(j,k) = sum_i w_i e^{2 pi i (j p_i + k q_i)/N} * (-i k)        (p_i = i.2 even slot, q_i = i.1 odd slot)
F side (blockF_lattice) at 2N^2 x: coefficient of e^{-2 pi (X^2+Y^2) x} at X = N m2 + q, Y = N m1 + p:
    f(X,Y) = w(X mod N, Y mod N) * X / N
FE  <=>  blockG(x) = -M * blockF(M x), M = 2 N^2, and e^{-pi(j^2+k^2)x} = e^{-2 pi (X^2+Y^2) x} when
(j,k) = (X+Y, X-Y)... we test the needed pointwise identity  g(j,k) = -M * f(X,Y)  for (j,k) = (Y+X, Y-X) forms
and report which pairing (if any) matches on a window."""
import cmath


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


def weights(n):
    N = 4 * n
    S = []
    for X in range(N):
        for Y in range(N):
            if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1:
                w = jac(X * X + Y * Y, n)
                if w:
                    S.append((X, Y, w))
    return N, S


def g(n, N, S, j, k):
    return sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S) * (-1j * k)


def f(N, S, X, Y):
    d = {(a, b): w for (a, b, w) in S}
    return d.get((X % N, Y % N), 0) * X / N


if __name__ == "__main__":
    for n in (5, 13):
        N, S = weights(n)
        M = 2 * N * N
        best = None
        for name, fmap in (("j=X+Y,k=X-Y", lambda X, Y: (X + Y, X - Y)), ("j=Y+X,k=Y-X", lambda X, Y: (Y + X, Y - X)),
                           ("j=X-Y,k=X+Y", lambda X, Y: (X - Y, X + Y)), ("j=Y-X,k=X+Y", lambda X, Y: (Y - X, X + Y))):
            err = 0.0
            for X in range(-9, 10):
                for Y in range(-9, 10):
                    j, k = fmap(X, Y)
                    err = max(err, abs(g(n, N, S, j, k) - (-M) * f(N, S, X, Y) * 0 - g(n, N, S, j, k) * 0))
            # direct test of the needed identity: sum over lattice points with same Gaussian exponent
            mism = 0
            for X in range(-9, 10):
                for Y in range(-9, 10):
                    j, k = fmap(X, Y)
                    lhs = g(n, N, S, j, k)
                    rhs = -M * f(N, S, X, Y)
                    if abs(lhs - rhs) > 1e-6 * max(1, abs(rhs)):
                        mism += 1
            print(n, name, "mismatches", mism, "of 361")
