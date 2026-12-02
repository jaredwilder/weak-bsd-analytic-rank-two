"""Codegen for GAP A piece 9: S(r1,r2) = sum_t c_t z^{(p_t r1 + q_t r2) mod 20} as an integer polynomial in z,
claimed value RHS(r1,r2) in Z[i] with i = z^5; certificate Q = (P - RHS)/Phi20 exactly (Phi20 = z^8-z^6+z^4-z^2+1).
Writes ga9_cases.lean (one theorem per residue pair) after checking every case numerically and algebraically."""
import cmath, math, sys
def chi5(n): return [0, 1, -1, -1, 1][n % 5]
def chi4(n): return [0, 1, 0, -1][n % 4]
T = []
for j in range(5):
    for l in range(5):
        T.append((chi5((4*l+1)**2 + (4*j)**2), 4*j, 4*l+1))
        T.append((chi5((4*l-1)**2 + (4*j+2)**2), 4*j+2, (4*l-1) % 20))
PHI = [1, 0, -1, 0, 1, 0, -1, 0, 1]  # coeffs low->high of z^8 - z^6 + z^4 - z^2 + 1
def rhs_poly(r1, r2):
    # returns integer poly (len 20) representing RHS with i = z^5
    P = [0] * 20
    if r1 % 2 == 1 and r2 % 2 == 1:
        v = -10 * chi4(r2) * chi5((r1*r1 + r2*r2) // 2)   # times i
        P[5] += v
    elif r1 % 2 == 0 and r2 % 2 == 0:
        v = -10 * chi5((r1*r1 + r2*r2) // 2) * (-1) ** (r2 // 2)
        P[0] += v
    return P
def lhs_poly(r1, r2):
    P = [0] * 20
    for c, p, q in T:
        P[(p * r1 + q * r2) % 20] += c
    return P
def divmod_poly(P, D):
    P = P[:]; Q = [0] * max(1, len(P) - len(D) + 1)
    for k in range(len(P) - len(D), -1, -1):
        coef = P[k + len(D) - 1] // D[-1]
        Q[k] = coef
        for i, d in enumerate(D): P[k + i] -= coef * d
    return Q, P
z = cmath.exp(2j * math.pi / 20)
out = []
ok = 0
for r1 in range(20):
    for r2 in range(20):
        L = lhs_poly(r1, r2); R = rhs_poly(r1, r2)
        num = sum(L[k] * z ** k for k in range(20)); rv = sum(R[k] * z ** k for k in range(20))
        assert abs(num - rv) < 1e-9, (r1, r2, num, rv)
        D = [a - b for a, b in zip(L, R)]
        Q, rem = divmod_poly(D, PHI)
        assert all(x == 0 for x in rem), (r1, r2, rem)
        ok += 1
        def poly_str(P):
            terms = [("(%d) * ζ ^ %d" % (c, k)) for k, c in enumerate(P) if c != 0]
            return " + ".join(terms) if terms else "0"
        out.append((r1, r2, poly_str(L), poly_str(R), poly_str(Q)))
print("cases verified:", ok)
with open("ga9_cases.lean", "w", encoding="utf-8") as f:
    for r1, r2, Ls, Rs, Qs in out:
        f.write("theorem S_%d_%d (ζ : ℂ) (hΦ : ζ ^ 8 - ζ ^ 6 + ζ ^ 4 - ζ ^ 2 + 1 = 0) :\n    %s = %s := by\n  linear_combination (%s) * hΦ\n\n" % (r1, r2, Ls, Rs, Qs))
print("wrote ga9_cases.lean")
