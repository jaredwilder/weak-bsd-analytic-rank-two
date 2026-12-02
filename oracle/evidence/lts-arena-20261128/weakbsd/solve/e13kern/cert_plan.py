"""E13 certificate plan: exact a_n = chi13(n)*hc(n) and the bounds that the Lean lemmas give
(w <= 4e^-b/b^2 [logexp_weight_le], w >= log X e^{-bX}/b [logexp_weight_ge], tail <= (4/c^2) r^(K+1)/(1-r))."""
import math
c = 2 * math.pi / math.sqrt(5408)
QR = {(k * k) % 13 for k in range(1, 13)}
chi = lambda n: 0 if n % 13 == 0 else (1 if n % 13 in QR else -1)
def hc(n):
    s = 0
    m = int(math.isqrt(n)) + 1
    for a in range(-m, m + 1):
        for b in range(-m, m + 1):
            if a * a + b * b == n and a % 2 == 1 and b % 2 == 0 and (a + b) % 4 == 1:
                s += a
    return s
a = {n: chi(n) * hc(n) for n in range(1, 201)}
nz = {n: v for n, v in a.items() if v != 0 and n <= 120}
print("nonzero a_n, n<=120:", nz)
up = lambda m: 4 * math.exp(-c * m) / (c * m) ** 2
def lo_w(m, X): return math.log(X) * math.exp(-c * m * X) / (c * m)
best1 = max((lo_w(1, X / 10), X / 10) for X in range(11, 200))
print("c", c, "w1 lower best", best1, "true", sum(1 for _ in []) )
for K in (60, 80, 100, 120):
    head = 0.0
    for n, v in a.items():
        if n > K: continue
        if v > 0:
            if n == 1: head += v * best1[0]
            else:
                head += v * max(lo_w(n, X / 10) for X in range(11, 100))
        elif v < 0:
            head += v * up(n)
    r = math.exp(-c)
    tail = (4 / c ** 2) * r ** (K + 1) / (1 - r)
    print("K", K, "head_lower", round(head, 4), "tail_upper", round(tail, 4))
