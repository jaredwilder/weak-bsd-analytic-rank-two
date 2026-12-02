from sympy import symbols, factor, prod, cancel, expand
q = symbols('q')
def P(m): return prod([1 - q**i for i in range(1, m + 1)])
def qb(n, k): return cancel(P(n) / (P(k) * P(n - k))) if 0 <= k <= n else 0
for n in range(1, 5):
    S = sum((-1)**k * (2*k + 1) * q**(k*(k+1)//2) * qb(2*n + 1, n - k) for k in range(n + 1))
    print('J', n, factor(expand(S)))
    S = sum(q**(k*(k+1)//2) * qb(2*n + 1, n - k) for k in range(n + 1))
    print('G?', n, factor(expand(S)))
