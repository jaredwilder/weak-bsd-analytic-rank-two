# plan.py - numeric plan for the E41 second-derivative certificate.
# F(t) = sum_k a_{k+1} e^{-c(k+1)t}, c = 2 pi / sqrt(53792); target S2 = int_1^inf log^2 t F(t) dt = sum a_{k+1} w2(c(k+1)).
import mpmath as mp, sympy, json, sys
mp.mp.dps = 30
n = 41
NMAX = 1200
def ap(p):
    if p == 2 or p == n: return 0
    s = 0
    for x in range(p):
        s += sympy.jacobi_symbol((x**3 - n*n*x) % p, p) if (x**3 - n*n*x) % p else 0
    return -s
a = [0]*(NMAX+1); a[1] = 1
apc = {}
for p in sympy.primerange(2, NMAX+1):
    apc[p] = ap(p)
for m in range(2, NMAX+1):
    f = sympy.factorint(m); v = 1
    for p, e in f.items():
        if p in (2, n): v *= 0; continue
        A = [1, apc[p]]
        for i in range(2, e+1): A.append(apc[p]*A[-1] - p*A[-2])
        v *= A[e]
    a[m] = v
c = 2*mp.pi/mp.sqrt(53792)
def w2(b): return mp.quad(lambda t: mp.log(t)**2*mp.exp(-b*t), [1, 10, 100, mp.inf])
K = int(sys.argv[1]) if len(sys.argv) > 1 else 600
W = [w2(c*(k+1)) for k in range(K)]
S = sum(a[k+1]*W[k] for k in range(K))
neg = sum(a[k+1]*W[k] for k in range(K) if a[k+1] < 0)
pos = sum(a[k+1]*W[k] for k in range(K) if a[k+1] > 0)
print("c", c, "S2_head", S, "pos", pos, "neg", neg, "L''(1)/2c-check", mp.mpf('8.21552')/c)
r = mp.exp(-c)
for KK in (300, 400, 450, 500, 550, 600):
    print(KK, "tail27", 27/c**3*r**(KK+1)/(1-r), "head", sum(a[k+1]*W[k] for k in range(min(KK,K))))
json.dump({"a": a, "c": str(c)}, open("coef41.json", "w"))
