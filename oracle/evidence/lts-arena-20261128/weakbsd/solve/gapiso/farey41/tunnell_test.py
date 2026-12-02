"""Is the Farey obstruction residual an exact L-value? (jspace idea 4, /thinkbigger step 10)
For odd squarefree n < LIMIT: residual vector res(n) (genR.py, empty = certificate exists).
Pass line (stated before running): every nonzero residual is c(n) * v for ONE common vector v, and
c(n) is proportional to (A(n) - 2 B(n))^2 (Tunnell, odd n: A = #{x^2+2y^2+8z^2 = n}, B = #{x^2+2y^2+32z^2 = n}).
Control: certificate cases must have A = 2B (Tunnell's L(E_n,1) = 0 criterion)."""
import json, os, subprocess, sys
from fractions import Fraction
from math import isqrt
from sympy import factorint
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 400

def tunnell(n, c):
    cnt = 0
    r = isqrt(n)
    for x in range(-r, r + 1):
        for y in range(-r, r + 1):
            rem = n - x * x - 2 * y * y
            if rem < 0:
                continue
            if rem % c:
                continue
            z2 = rem // c
            z = isqrt(z2)
            if z * z == z2:
                cnt += 1 if z == 0 else 2
    return cnt

rows = []
for n in range(3, LIMIT, 2):
    if any(e > 1 for e in factorint(n).values()):
        continue
    out = subprocess.run([sys.executable, "genR.py", str(n)], capture_output=True, text=True).stdout
    cert = "CERT" in out
    res = json.load(open(f"resK{n}.json"))["res"] if (not cert and os.path.exists(f"resK{n}.json")) else None
    A, B = tunnell(n, 8), tunnell(n, 32)
    rows.append((n, cert, res, A, B))

# common direction
nz = [r for r in rows if r[2] is not None]
v0 = nz[0][2]
i0 = next(i for i, x in enumerate(v0) if x)
coef = {}
collinear = True
for n, cert, res, A, B in nz:
    c = Fraction(res[i0], v0[i0])
    if any(Fraction(res[i]) != c * v0[i] for i in range(48)):
        collinear = False
    coef[n] = c
print("rank-0 residuals:", len(nz), " all collinear with one vector:", collinear)
ctrl = [(n, A, B) for n, cert, res, A, B in rows if cert and A != 2 * B]
print("control (cert cases with A != 2B):", len(ctrl), ctrl[:5])
ratios = {}
for n, cert, res, A, B in nz:
    t = (A - 2 * B) ** 2
    ratios[n] = None if t == 0 else coef[n] / t
vals = set(ratios.values())
print("distinct c(n)/(A-2B)^2 ratios:", len(vals), sorted(vals, key=lambda q: (q is None, q))[:8])
print("sample n, c(n), A-2B:", [(n, str(coef[n]), A - 2 * B) for n, cert, res, A, B in nz[:12]])
