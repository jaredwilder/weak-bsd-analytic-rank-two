"""explore.py: float feasibility of the E41-style head/tail certificate for y^2=x^3-p^2x.
Lower bound S(K) = sum_{k<K} a_k * (Lstair_k if a_k>0 else Ub_k) (positives optional), tail T(K)."""
import math, sys
L2 = math.log(2)

def hc_table(K):
    h = [0]*(K+2); r = math.isqrt(K+1)
    for a in range(-r, r+1):
        if a % 2 != 1: continue
        for b in range(-r, r+1):
            m = a*a+b*b
            if m <= K+1 and b % 2 == 0 and (a+b) % 4 == 1:
                h[m] += a
    return h
def jac(m, n):
    r = m % n
    return 0 if r == 0 else (1 if pow(r, (n-1)//2, n) == 1 else -1)
def q(u): return 1/(1+u+u*u/2)
def Ub(u, j):
    s = 2.0**j; A = j*L2 - 1 + 1/s
    return q(u)*(A*A/u + 3*A/(s*u*u) + 4/(s*s*u**3))
def Ubest(u): return min((Ub(u, j), j) for j in range(0, 40))
def Lst(v):
    J = 0
    while v*2**(J+1) <= 8: J += 1
    return sum(L2**2*(2*j+1)*(1-v*2**(j+1)/8)**8 for j in range(J))/v, J

for p in [int(x) for x in sys.argv[1:]]:
    M = 2*(4*p)**2; c = 2*math.pi/math.sqrt(M)
    Kmax = 40000
    h = hc_table(Kmax)
    best = None
    S_neg = Lst(c)[0]; S_all = Lst(c)[0]; nneg = 0; npos = 0
    for k in range(1, Kmax):
        a = jac(k+1, p)*h[k+1]
        u = c*(k+1)
        if a < 0: S_neg += a*Ubest(u)[0]; S_all += a*Ubest(u)[0]; nneg += 1
        elif a > 0:
            L = Lst(u)[0]
            if L > 0: S_all += a*L; npos += 1
        K = k+1
        T = 4/(c**3*(K+1))*q(c)**(K+1)/(1-q(c))
        if T < 0.5*S_all and best is None:
            best = (K, S_neg, S_all, T, nneg, npos)
        if K in (300, 1000, 2000, 5000, 10000, 20000):
            print(p, "K", K, "Sneg", round(S_neg, 2), "Sall", round(S_all, 2), "T", "%.3g" % T, nneg, npos)
    print(p, "c", c, "first K with T<Sall/2:", best)
