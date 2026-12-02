"""Find the cancellation mechanism behind famG_odd: for odd m, which lattice symmetry T has g(T(j,k)) = -g(j,k)?
g(j,k) = sum_i w_i e^{2 pi i (j Y_i + k X_i)/N} (-i k), N = 4n, weights chi_n(X^2+Y^2) on normalized residues."""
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


def setup(n):
    N = 4 * n
    S = [(X, Y, jac(X * X + Y * Y, n)) for X in range(N) for Y in range(N)
         if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1 and jac(X * X + Y * Y, n)]
    return N, S


def g(N, S, j, k):
    return sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S) * (-1j * k)


TS = {"(-j,k)": lambda j, k: (-j, k), "(j,-k)": lambda j, k: (j, -k), "(k,j)": lambda j, k: (k, j),
      "(-k,j)": lambda j, k: (-k, j), "(k,-j)": lambda j, k: (k, -j), "(j+2n,k)": None, "(j,k+2n)": None}

if __name__ == "__main__":
    for n in (5, 13):
        N, S = setup(n)
        pts = [(j, k) for j in range(-15, 16) for k in range(-15, 16) if (j * j + k * k) % 2 == 1]
        zero = sum(1 for (j, k) in pts if abs(g(N, S, j, k)) < 1e-9)
        print("n=%d odd-norm points %d, g==0 pointwise at %d" % (n, len(pts), zero))
        for name, T in TS.items():
            if T is None:
                T = (lambda j, k: (j + 2 * n, k)) if name == "(j+2n,k)" else (lambda j, k: (j, k + 2 * n))
            anti = sum(1 for (j, k) in pts if abs(g(N, S, *T(j, k)) + g(N, S, j, k)) < 1e-9)
            print("   %-10s g(T)=-g at %d/%d" % (name, anti, len(pts)))
