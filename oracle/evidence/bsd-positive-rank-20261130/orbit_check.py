"""Find the POINTWISE finite form of fam_coeff_identity.

g(j,k) = sum_i w_i e^{2 pi i (j Y_i + k X_i)/N} (-i k)     (G-side lattice coefficient)
f(X,Y) = w(X mod N, Y mod N) X / N                         (F-side lattice coefficient at 2N^2 x)
2(X^2+Y^2) = |(1+i)(X+iY)|^2, so candidate partner of (X,Y) is (j,k) = (X-Y, X+Y) up to the 8 symmetries
(u in {1,i,-1,-i}, and conjugation). For each symmetry we test g(T(X,Y)) == -M f(X,Y) on a window, and also
whether g vanishes off the image of the support (so the fiber sums collapse to one term)."""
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
    return N, S, {(X, Y): w for (X, Y, w) in S}


def g(N, S, j, k):
    return sum(w * cmath.exp(2j * cmath.pi * (j * Y + k * X) / N) for (X, Y, w) in S) * (-1j * k)


def f(N, W, X, Y):
    return W.get((X % N, Y % N), 0) * X / N


SYMS = {
    "(X-Y,X+Y)": lambda X, Y: (X - Y, X + Y), "(X+Y,X-Y)": lambda X, Y: (X + Y, X - Y),
    "(Y-X,X+Y)": lambda X, Y: (Y - X, X + Y), "(X+Y,Y-X)": lambda X, Y: (X + Y, Y - X),
    "(-X-Y,X-Y)": lambda X, Y: (-X - Y, X - Y), "(X-Y,-X-Y)": lambda X, Y: (X - Y, -X - Y),
    "(Y+X,X-Y)*": lambda X, Y: (Y + X, X - Y), "(Y-X,-X-Y)": lambda X, Y: (Y - X, -X - Y),
}

if __name__ == "__main__":
    for n in (5, 13):
        N, S, W = setup(n)
        M = 2 * N * N
        pts = [(X, Y) for X in range(-12, 13) for Y in range(-12, 13) if abs(f(N, W, X, Y)) > 0]
        for name, T in SYMS.items():
            ok = sum(1 for (X, Y) in pts if abs(g(N, S, *T(X, Y)) - (-M) * f(N, W, X, Y)) < 1e-6 * M)
            okneg = sum(1 for (X, Y) in pts if abs(g(N, S, *T(X, Y)) + (-M) * f(N, W, X, Y)) < 1e-6 * M)
            print("n=%d %-12s match %d/%d  match-with-sign-flip %d/%d" % (n, name, ok, len(pts), okneg, len(pts)))
        # support of g on a window: how many lattice points carry nonzero g
        nzg = sum(1 for j in range(-20, 21) for k in range(-20, 21) if abs(g(N, S, j, k)) > 1e-6)
        print("n=%d nonzero g points in [-20,20]^2: %d ; nonzero f points in [-12,12]^2: %d" % (n, nzg, len(pts)))
