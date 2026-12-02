"""2-cover point search on y^2 = x^3 - n^2 x: x = d1*(a/b)^2, x - n = d2*(c/b)^2 square-class splitting.
Finds points of far larger height than a naive x = a/b^2 sweep. Usage: python cover_search.py 29 37 53 61 [bound]
"""
import math
import sys
from fractions import Fraction as F


def sqfree_divs(n):
    ps = [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1))]
    out = [1]
    for p in ps:
        out += [d * p for d in out]
    return [s * d for d in out for s in (1, -1)]


def is_sq(z):
    if z < 0:
        return False
    r = math.isqrt(z)
    return r * r == z


def search(n, bound):
    d1s = sqfree_divs(2 * n)
    for d1 in d1s:
        for d2 in d1s:
            for b in range(1, bound + 1):
                nb2 = n * b * b
                for a in range(1, bound + 1):
                    if math.gcd(a, b) != 1:
                        continue
                    u = d1 * a * a - nb2  # = d2 c^2
                    if u == 0 or u % d2:
                        continue
                    if not is_sq(u // d2):
                        continue
                    w = d1 * a * a + nb2  # must be d1 d2 e^2
                    if w % (d1 * d2) or not is_sq(w // (d1 * d2)):
                        continue
                    x = F(d1 * a * a, b * b)
                    r = x ** 3 - n * n * x
                    num, den = r.numerator, r.denominator
                    if is_sq(num) and is_sq(den):
                        y = F(math.isqrt(num), math.isqrt(den))
                        if y != 0:
                            return x, y
    return None


if __name__ == "__main__":
    args = [int(a) for a in sys.argv[1:]]
    bound = 400
    ns = args
    for n in ns:
        print(n, search(n, bound), flush=True)
