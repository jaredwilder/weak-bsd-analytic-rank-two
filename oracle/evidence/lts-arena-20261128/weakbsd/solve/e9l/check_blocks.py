"""E9 (y^2 = x^3 - 9x) block-sum check: c9(n) = sum over 144 residue blocks (x mod 12, y mod 12)
with weight W(r,q) = [Normd r q] * chi12(r^2+q^2), versus a_n(E9) from point counts (Euler product)."""
import math

N = 300

def chi12(n):
    m = n % 12
    return 1 if m in (1, 11) else (-1 if m in (5, 7) else 0)

def normd(x, y):
    return x % 2 == 1 and y % 2 == 0 and (x + y) % 4 == 1

W = {(r, q): (chi12(r * r + q * q) if normd(r, q) else 0) for r in range(12) for q in range(12)}
S = [k for k, v in W.items() if v != 0]

# block sum: sum over lattice points x = 12n + r, y = 12m + q
c9 = [0] * (N + 1)
B = int(math.isqrt(N)) + 2
for x in range(-B, B + 1):
    for y in range(-B, B + 1):
        n = x * x + y * y
        if 1 <= n <= N:
            c9[n] += W[(x % 12, y % 12)] * x

def isprime(p):
    return p > 1 and all(p % d for d in range(2, int(math.isqrt(p)) + 1))

def ap(p):
    if p in (2, 3):
        return 0
    cnt = sum(1 for x in range(p) for y in range(p) if (y * y - (x ** 3 - 9 * x)) % p == 0)
    return p - cnt  # a_p = p + 1 - #E(F_p) with #E = cnt + 1

a = [0] * (N + 1)
a[1] = 1
apc = {p: ap(p) for p in range(2, N + 1) if isprime(p)}
# a_n multiplicative; at p^k: good p: a_{p^{k+1}} = a_p a_{p^k} - p a_{p^{k-1}}; bad: 0
def apk(p, k):
    if p in (2, 3):
        return 1 if k == 0 else 0
    v = [1, apc[p]]
    while len(v) <= k:
        v.append(apc[p] * v[-1] - p * v[-2])
    return v[k]
for n in range(2, N + 1):
    m, r = n, 1
    for p in apc:
        if m % p == 0:
            k = 0
            while m % p == 0:
                m //= p; k += 1
            r *= apk(p, k)
    a[n] = r

bad = [n for n in range(1, N + 1) if a[n] != c9[n]]
print("BLOCKS", len(S), sorted(S))
print("FIRST", [(n, c9[n]) for n in range(1, 30) if c9[n]])
print("MISMATCH", bad[:20])
print("RESULT", "PASS" if not bad else "FAIL", "n<=%d" % N)
