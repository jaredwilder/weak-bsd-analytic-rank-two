# E13: y^2 = x^3 - 169x. Classes (sq x, sq(x-13)) with d1 | 169 squarefree, d2 | 338 squarefree.
from fractions import Fraction as F
def sqf(q):
    q = F(q); n = q.numerator * q.denominator; s = -1 if n < 0 else 1; n = abs(n); r = 1; p = 2
    while p * p <= n:
        while n % (p * p) == 0: n //= p * p
        if n % p == 0: r *= p; n //= p
        p += 1
    return s * r * n
def mulc(a, b): return sqf(a * b)
D1 = [1, -1, 13, -13]; D2 = [1, -1, 2, -2, 13, -13, 26, -26]
sign_ok = [(a, b) for a in D1 for b in D2 if (a > 0) == (b > 0)]
print("sign-consistent classes:", len(sign_ok))
print("2 is a square mod 13:", any(i * i % 13 == 2 for i in range(13)), "(False => u^2-2v^2=13 has no rational point: kills (1,2))")
x = F(11432100241, 375584400)
assert (x**3 - 169*x) > 0
gens = [(-1, -13), (13, 2), (sqf(x), sqf(x - 13))]
print("P class:", gens[2])
img = {(1, 1)}
for g in gens:
    img |= {(mulc(a, g[0]), mulc(b, g[1])) for a, b in img}
print("image of <T0,T13,P> (lower bound):", len(img), sorted(img))
S = [c for c in sign_ok if c != (1, 2)]
print("S (sign cut + 13-adic conic cut):", len(S), S)
print("image subset of S:", img <= set(S))
