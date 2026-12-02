"""For y^2 = x^3 - n^2 x (n odd prime): which descent classes (g1, g2), x = g1 r1^2, x - n = g2 r2^2,
are killed by the conic g1 a^2 - g2 b^2 = n alone (Hilbert symbols at 2, n, inf).
Usage: python conic_cut.py n"""
import sys

n = int(sys.argv[1])


def v(a, p):
    k = 0
    while a % p == 0:
        a //= p; k += 1
    return k, a


def hilbert(a, b, p):
    if p == 0:
        return -1 if (a < 0 and b < 0) else 1
    al, u = v(a, p)
    be, w = v(b, p)
    if p == 2:
        e = lambda x: ((x - 1) // 2) % 2
        o = lambda x: ((x * x - 1) // 8) % 2
        s = (e(u) * e(w) + al * o(w) + be * o(u)) % 2
        return -1 if s else 1
    leg = lambda x: 1 if pow(x % p, (p - 1) // 2, p) == 1 else -1
    r = (-1) ** ((al * be * ((p - 1) // 2)) % 2)
    return r * (leg(u) ** be) * (leg(w) ** al)


def soluble(g1, g2):
    # g1 a^2 - g2 b^2 = n c^2 nontrivially  <=>  (g1*n, g2*n)... use: a^2 = (g2/g1) b^2 + (n/g1) c^2
    A, B = g2 * g1, n * g1  # same square classes as g2/g1, n/g1
    return all(hilbert(A, B, p) == 1 for p in (0, 2, n))


cl = [(a, b) for a in (1, n) for b in (1, 2, n, 2 * n)] + [(-a, -b) for a in (1, n) for b in (1, 2, n, 2 * n)]
keep = [c for c in cl if soluble(*c)]
print(f"n={n}: sign-compatible {len(cl)}; conic-soluble {len(keep)}: {keep}")
print("killed:", [c for c in cl if c not in keep])


def sol3(P, Q, R):
    """P a^2 + Q b^2 = R c^2 nontrivially soluble over Q."""
    return all(hilbert(P * R, Q * R, p) == 1 for p in (0, 2, n))


def bad(P, Q, R):
    return [p for p in (0, 2, n) if hilbert(P * R, Q * R, p) != 1]


for g1, g2 in cl:
    if not soluble(g1, g2):
        print((g1, g2), "C1", f"{g1}a^2 - {g2}b^2 = {n}", "fails at", bad(g1, -g2, n))
for g1, g2 in keep:
    g3 = g1 * g2
    if not sol3(g3, -g1, n):
        print((g1, g2), "C2", f"{g3}c^2 - {g1}a^2 = {n}", "fails at", bad(g3, -g1, n))
    elif not sol3(g3, -g2, 2 * n):
        print((g1, g2), "C3", f"{g3}c^2 - {g2}b^2 = {2 * n}", "fails at", bad(g3, -g2, 2 * n))
for g1, g2 in keep:
    g3 = g1 * g2  # class of x + n
    c2 = sol3(g1, -g3, -n)       # g1 a^2 - g3 c^2 = -n
    c3 = sol3(g3, -g2, 2 * n)    # g3 c^2 - g2 b^2 = 2n
    print((g1, g2), "C2(x vs x+n)", c2, "C3(x+n vs x-n)", c3)
