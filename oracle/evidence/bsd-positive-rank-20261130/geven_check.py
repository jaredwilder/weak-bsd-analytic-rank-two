"""famG_even, pointwise: find the closed form of the Gauss sum
T(j,k) = sum_{(X,Y) normalized mod 4n} chi_n(X^2+Y^2) e((Y j + X k)/4n) at j+k even."""
import cmath
from godd_check import jac, setup


def T(N, S, j, k):
    return sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S)


if __name__ == "__main__":
    for n in (5, 13):
        N, S = setup(n)
        print("n=%d |S|=%d" % (n, len(S)))
        for (j, k) in [(0, 0), (1, 1), (1, -1), (-1, 1), (2, 0), (0, 2), (3, 1), (1, 3), (2, 2), (3, -1), (4, 2), (5, 1), (n, n), (2 * n, 0)]:
            t = T(N, S, j, k)
            c = jac((j * j + k * k) // 2, n) if (j * j + k * k) % 2 == 0 else None
            print("  (j,k)=(%3d,%3d) T=%s  T/n=%s  chi((j2+k2)/2)=%s  e(-(j+k)/4)=%s" % (
                j, k, "%.4f%+.4fi" % (t.real, t.imag), "%.4f%+.4fi" % ((t / n).real, (t / n).imag), c,
                "%.3f%+.3fi" % (cmath.exp(-2j * cmath.pi * (j + k) / 4).real, cmath.exp(-2j * cmath.pi * (j + k) / 4).imag)))
