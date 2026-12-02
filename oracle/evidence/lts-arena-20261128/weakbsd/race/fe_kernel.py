"""GAP A design: find the exact self-duality of the E5 kernel combination.
F(x) = sum c * evenKernel(p/20)(x) * oddKernel(q/20)(x), G(x) = sum c * cosKernel(p/20)(x) * sinKernel(q/20)(x)
(the g-side of each cmFEPair). Search G(x) = kappa * F(lam * x)."""
import math
R = range(-60, 61)
def chi(n): return [0, 1, -1, -1, 1][n % 5]
def even(a, x): return sum(math.exp(-math.pi * (n + a) ** 2 * x) for n in R)
def odd(b, x): return sum((n + b) * math.exp(-math.pi * (n + b) ** 2 * x) for n in R)
def cosk(a, x): return sum(math.cos(2 * math.pi * n * a) * math.exp(-math.pi * n * n * x) for n in R)
def sink(b, x): return sum(n * math.sin(2 * math.pi * n * b) * math.exp(-math.pi * n * n * x) for n in R)
terms = []
for j in range(5):
    for l in range(5):
        terms.append((chi((4 * l + 1) ** 2 + (4 * j) ** 2), 4 * j / 20, (4 * l + 1) / 20))
        terms.append((chi((4 * l - 1) ** 2 + (4 * j + 2) ** 2), (4 * j + 2) / 20, (4 * l - 1) / 20))
def F(x): return sum(c * even(a, x) * odd(b, x) for c, a, b in terms)
def G(x): return sum(c * cosk(a, x) * sink(b, x) for c, a, b in terms)
for lam in (1, 4, 16, 25, 100, 400, 1 / 4, 1 / 16, 1 / 25, 1 / 100, 1 / 400):
    rs = []
    for x in (0.02, 0.03, 0.05):
        f = F(lam * x)
        rs.append(G(x) / f if abs(f) > 1e-300 else float('nan'))
    print("lam=%-8g ratios=%s" % (lam, ["%.6g" % r for r in rs]))
