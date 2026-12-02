"""famG_even split, both halves checked numerically.
(A) pointwise Gauss sum: j+k even => T(j,k) = -2n chi_n((j^2+k^2)/2) i^k
(B) lattice fiber:      sum_{j^2+k^2=2K} k i^(k+1) = -4 hcQ(K), hcQ(K) = sum_{normalized X^2+Y^2=K} X"""
import cmath
from godd_check import setup
from geven_check import T
from godd_check import jac

if __name__ == "__main__":
    for n in (5, 13, 29):
        N, S = setup(n)
        bad = tot = 0
        for j in range(-12, 13):
            for k in range(-12, 13):
                if (j + k) % 2:
                    continue
                tot += 1
                pred = -2 * n * jac((j * j + k * k) // 2, n) * (1j ** (k % 4))
                if abs(T(N, S, j, k) - pred) > 1e-6:
                    bad += 1
        print("A n=%d: %d/%d points match" % (n, tot - bad, tot))
    bad = 0
    for K in range(0, 200):
        R = int(K ** 0.5) + 2
        lhs = sum(k * (1j ** ((k + 1) % 4)) for j in range(-2 * R, 2 * R + 1) for k in range(-2 * R, 2 * R + 1)
                  if j * j + k * k == 2 * K)
        hc = sum(X for X in range(-R, R + 1) for Y in range(-R, R + 1)
                 if X % 2 == 1 and Y % 2 == 0 and (X + Y) % 4 == 1 and X * X + Y * Y == K)
        if abs(lhs + 4 * hc) > 1e-9:
            bad += 1
            print("  B miss K=%d lhs=%s hc=%d" % (K, lhs, hc))
    print("B: %d/200 K match" % (200 - bad))
