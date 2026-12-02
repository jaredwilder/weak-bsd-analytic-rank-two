"""GAP A: the per-lattice-point coefficient of G (g-side). W(m,n) = sum_t c_t e(p_t m/20) * (-i n) e(q_t n/20).
Test W(m,n) == -40 * n * chi5((m^2+n^2)/2) * D(m mod 8, n mod 8) and print D table."""
import cmath, math
def chi(n): return [0, 1, -1, -1, 1][n % 5]
terms = []
for j in range(5):
    for l in range(5):
        terms.append((chi((4*l+1)**2 + (4*j)**2), 4*j, 4*l+1))
        terms.append((chi((4*l-1)**2 + (4*j+2)**2), 4*j+2, 4*l-1))
def W(m, n):
    return sum(c * cmath.exp(2j*math.pi*(p*m + q*n)/20) for c, p, q in terms) * (-1j) * n
D = {}
bad = 0
for m in range(-40, 41):
    for n in range(-40, 41):
        w = W(m, n)
        if n == 0:
            assert abs(w) < 1e-9; continue
        if (m*m + n*n) % 2:
            if abs(w) > 1e-9: bad += 1
            continue
        k = chi((m*m + n*n)//2)
        if k == 0:
            if abs(w) > 1e-9: bad += 1
            continue
        d = w / (-40 * n * k)
        key = (m % 8, n % 8)
        D.setdefault(key, set()).add(complex(round(d.real, 6), round(d.imag, 6)))
print("violations of the zero pattern:", bad)
for key in sorted(D): print(key, D[key])
