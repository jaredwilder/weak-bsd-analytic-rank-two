"""Sign of the newform kernel f_E(x) = sum a_n exp(-2 pi n x / sqrt(N)) on (1, X] for rank-one curves.
Pass line (pre-registered): f_E > 0 on every grid point of (1, 40]. a_n from point counts (good p),
a_p for bad p from the reduction type, extended multiplicatively; Hecke recursion at good p.
Usage: python kernel_sign.py
"""
import math

def ap_good(a4, a6, p):
    # y^2 = x^3 + a4 x + a6 over F_p (p odd)
    cnt = 0
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    for x in range(p):
        cnt += sq[(x * x * x + a4 * x + a6) % p]
    return p - cnt  # p + 1 - (cnt + 1)

def coeffs(a4, a6, bad, M):
    """bad: dict p -> a_p for bad primes (0 additive, +-1 multiplicative)."""
    spf = list(range(M + 1))
    for i in range(2, int(M ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, M + 1, i):
                if spf[j] == j:
                    spf[j] = i
    a = [0] * (M + 1)
    a[1] = 1
    cache = {}
    for n in range(2, M + 1):
        p = spf[n]
        m, k = n, 0
        while m % p == 0:
            m //= p
            k += 1
        if (p, k) not in cache:
            if p in bad:
                cache[(p, k)] = bad[p] ** k
            else:
                ap = cache.get((p, 1)) if k > 1 else None
                if ap is None:
                    ap = ap_good(a4, a6, p)
                    cache[(p, 1)] = ap
                prev, cur = 1, ap
                for _ in range(k - 1):
                    prev, cur = cur, ap * cur - p * prev
                cache[(p, k)] = cur if k >= 1 else 1
        a[n] = cache[(p, k)] * a[m]
    return a

def kernel(a, N, x):
    c = 2 * math.pi * x / math.sqrt(N)
    return sum(a[n] * math.exp(-c * n) for n in range(1, len(a)))

CURVES = [
    # (name, a4, a6, N, bad a_p, expected rank)
    ("y^2=x^3-2x (256)", -2, 0, 256, {2: 0}, 1),
    ("y^2=x^3-25x (800, n=5)", -25, 0, 800, {2: 0, 5: 0}, 1),
    ("y^2=x^3-36x (576, n=6)", -36, 0, 576, {2: 0, 3: 0}, 1),
    ("control y^2=x^3-x (32, rank 0)", -1, 0, 32, {2: 0}, 0),
]

if __name__ == "__main__":
    M = 6000
    for name, a4, a6, N, bad, r in CURVES:
        a = coeffs(a4, a6, bad, M)
        xs = [1 + i * 0.01 for i in range(1, 3901)]
        vals = [kernel(a, N, x) for x in xs]
        neg = [x for x, v in zip(xs, vals) if v <= 0]
        f1 = kernel(a, N, 1.0)
        print(f"{name}: rank {r}  f(1)={f1:+.3e}  min on (1,40]={min(vals):+.3e}  "
              f"nonpositive points={len(neg)}" + (f" first at x={neg[0]:.2f}" if neg else "") +
              f"  VERDICT={'PASS' if not neg else 'FAIL'}")
