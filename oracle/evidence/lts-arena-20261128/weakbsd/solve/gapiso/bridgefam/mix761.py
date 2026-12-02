"""mix761.py p r k1 K: fine base-r staircase (with tangent tail at R) for k < k1 both signs, crude Ub for negatives
beyond k1, positives beyond k1 dropped. Float feasibility only."""
import math, sys
L2 = math.log(2)
def hc_table(N):
    h = [0]*(N+1); r = math.isqrt(N)
    for a in range(-r, r+1):
        if a % 2 != 1: continue
        for b in range(-r, r+1):
            m = a*a+b*b
            if m <= N and b % 2 == 0 and (a+b) % 4 == 1:
                h[m] += a
    return h
def jac(m, n):
    x = m % n
    return 0 if x == 0 else (1 if pow(x, (n-1)//2, n) == 1 else -1)
def ub_crude(u):
    best = 1e300
    for j in range(40):
        s = 2.0**j; A = j*L2-1+1/s
        best = min(best, (1/(1+u+u*u/2))*(A*A/u+3*A/(s*u*u)+4/(s*s*u**3)))
    return best
def em(x, N=32): return (1+x/N)**(-N)          # e^{-x} <= (1+x/N)^-N
def el(x): return (1-x/8)**8 if x <= 8 else 0  # (1-x/8)^8 <= e^{-x}
p = int(sys.argv[1]); r = float(sys.argv[2]); k1 = int(sys.argv[3]); K = int(sys.argv[4])
lu = math.log(r)*1.0005; ll = math.log(r)*0.9995
M = 2*(4*p)**2; c = 2*math.pi/math.sqrt(M)
def fine_up(b):
    R = 1.0; I = 0
    while R*b < 12: R *= r; I += 1
    s = sum((2*j+1)*lu*lu*em(b*r**j) for j in range(I))/b
    return s + em(b*R)*(I*I*lu*lu/b + 2*I*lu/(R*b*b) + 2/(R*R*b**3))
def fine_lo(b):
    return sum((2*j+1)*ll*ll*el(b*r**(j+1)) for j in range(400) if b*r**(j+1) <= 8)/b
h = hc_table(K+1); S = 0; nf = 0; nc = 0
for k in range(K):
    a = jac(k+1, p)*h[k+1]
    if a == 0: continue
    b = c*(k+1)
    if k < k1:
        S += a*(fine_lo(b) if a > 0 else fine_up(b)); nf += 1
    elif a < 0:
        S += a*ub_crude(b); nc += 1
print(p, "r", r, "k1", k1, "K", K, "S", round(S, 2), "fine terms", nf, "crude neg", nc)
