"""Numeric check of the dual residue formula SD(m,n) = R(m,n) for N = 4p (p = 5 reproduces E5's R)."""
import cmath
def run(p):
    N = 4 * p
    QR = {(k * k) % p for k in range(1, p)}
    chi = lambda n: 0 if n % p == 0 else (1 if n % p in QR else -1)
    normd = lambda x, y: x % 2 == 1 and y % 2 == 0 and (x + y) % 4 == 1
    S = [(r, q) for r in range(N) for q in range(N) if normd(r, q)]
    W = {i: chi(i[0] ** 2 + i[1] ** 2) for i in S}
    z = lambda k: cmath.exp(2j * cmath.pi * k / N)
    def SD(m, n): return sum(W[i] * z(i[1] * m + i[0] * n) for i in S)
    chi4 = lambda n: 1 if n % 4 == 1 else (-1 if n % 4 == 3 else 0)
    bad = 0
    for m in range(N):
        for n in range(N):
            v = SD(m, n)
            if m % 2 == 1 and n % 2 == 1: R = -2 * p * chi4(n) * chi((m * m + n * n) // 2) * 1j
            elif m % 2 == 0 and n % 2 == 0: R = -2 * p * chi((m * m + n * n) // 2) * (-1) ** (n // 2)
            else: R = 0
            if abs(v - R) > 1e-6: bad += 1
    print("p", p, "|S|", len(S), "bad", bad, "chi(2)", chi(2), "chi(-1)", chi(-1), "chi(10)", chi(10))
run(5); run(13)
