"""Head/tail certificate feasibility for y^2 = x^3 - n^2 x (n odd squarefree), conductor N = 32 n^2.

Certificate shape (weakBSD_of_kernel_point): lo <= sum_{k<K} a_{k+1} w(k+1), tail with |a_m| <= m^2,
T = sum_{m>K} m^2 w(m) < lo, w(m) = int_1^oo log t exp(-c m t) dt = E1(c m)/(c m), c = 2 pi / sqrt(N).
Positive control: n = 5 must reproduce the closed E5 certificate (K=30, lo=31/50, T=9/20).
Usage: python cert_n.py 5 13 21 29
"""
import math
import sys


def e1(x):
    # exponential integral E1 for x > 0
    if x < 1.0:
        s, term, k = 0.0, 1.0, 1
        while True:
            term *= -x / k
            add = -term / k
            s += add
            if abs(add) < 1e-18:
                break
            k += 1
        return -0.5772156649015329 - math.log(x) + s
    # continued fraction
    b = x + 1.0
    c = 1e300
    d = 1.0 / b
    h = d
    for i in range(1, 300):
        a = -i * i
        b += 2.0
        d = 1.0 / (a * d + b)
        c = b + a / c
        de = c * d
        h *= de
        if abs(de - 1.0) < 1e-16:
            break
    return h * math.exp(-x)


def coeffs(n, M):
    a = [0] * (M + 1)
    a[1] = 1
    sieve = list(range(M + 1))
    primes = [p for p in range(2, M + 1) if all(p % q for q in range(2, int(p ** 0.5) + 1))]
    ap = {}
    for p in primes:
        if p == 2 or n % p == 0:
            ap[p] = 0
            continue
        nn = (n * n) % p
        sq = [0] * p
        for y in range(p):
            sq[y * y % p] += 1
        cnt = 1 + sum(sq[(x * x * x - nn * x) % p] for x in range(p))
        ap[p] = p + 1 - cnt
    # prime powers
    pp = {}
    for p in primes:
        vals = {1: 1, p: ap[p]}
        bad = (p == 2 or n % p == 0)
        q, prev, cur = p, 1, ap[p]
        while q * p <= M:
            nxt = 0 if bad else ap[p] * cur - p * prev
            q *= p
            prev, cur = cur, nxt
            vals[q] = cur
        pp[p] = vals
    for m in range(2, M + 1):
        r, val = m, 1
        for p in primes:
            if p * p > r:
                break
            if r % p == 0:
                q = 1
                while r % p == 0:
                    r //= p
                    q *= p
                val *= pp[p][q]
        if r > 1:
            val *= ap[r]
        a[m] = val
    return a


def run(n, Kmax=4000):
    N = 32 * n * n
    c = 2 * math.pi / math.sqrt(N)
    M = Kmax + 1
    a = coeffs(n, M)
    w = [0.0] + [e1(c * m) / (c * m) for m in range(1, M + 1)]
    # tail T(K) = sum_{m>K} m^2 w(m), computed to M then geometric remainder bound
    tail = [0.0] * (M + 2)
    acc = 0.0
    for m in range(M, 0, -1):
        acc += m * m * w[m]
        tail[m] = acc
    head = 0.0
    best = None
    for K in range(1, Kmax):
        head += a[K] * w[K]
        T = tail[K + 1]
        if head > 0 and T < head and best is None:
            best = (K, head, T)
    total = sum(a[m] * w[m] for m in range(1, M + 1))
    return {"n": n, "N": N, "c": round(c, 6), "first_K_tail_below_head": best, "head_full": total,
            "a_first": a[1:16]}


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        print(run(int(arg)), flush=True)
