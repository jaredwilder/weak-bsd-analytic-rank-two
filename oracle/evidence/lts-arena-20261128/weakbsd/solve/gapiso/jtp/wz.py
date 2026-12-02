from sympy import symbols, factor, prod, cancel
q = symbols('q')
def P(m): return prod([1 - q**i for i in range(1, m + 1)])
def FJ(n, k): return (-1)**k*(2*k+1)*q**(k*(k+1)//2)*P(2*n+1)/(P(n-k)*P(n+k+1)*P(n)**2) if 0 <= k <= n else 0
def FG(n, k): return q**(k*(k+1)//2)*P(2*n+1)/(P(n-k)*P(n+k+1)*prod([1+q**i for i in range(1,n+1)])**2) if 0 <= k <= n else 0
for name, F in (('J', FJ), ('G', FG)):
    for n in range(0, 4):
        for k in range(0, n + 2):
            G = sum(F(n+1, j) - F(n, j) for j in range(k))
            f = F(n+1, k)
            print(name, n, k, factor(cancel(G / f)) if f != 0 else factor(cancel(G)))
