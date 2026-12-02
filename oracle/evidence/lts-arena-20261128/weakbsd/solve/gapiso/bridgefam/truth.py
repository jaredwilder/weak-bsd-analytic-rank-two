"""truth.py: true sum_k a_k w(c(k+1)) (numerical) vs the certificate bounds, per p."""
import math, sys
import numpy as np
from explore import hc_table, jac, Ubest, Lst
x = np.linspace(0, 12, 200001)  # t = e^x, dt = e^x dx
t = np.exp(x); dx = x[1]-x[0]
def w(u):
    f = x*x*np.exp(-u*t)*t
    return float(np.sum(f)*dx - 0.5*f[0]*dx)
for p in [int(a) for a in sys.argv[1:]]:
    M = 2*(4*p)**2; c = 2*math.pi/math.sqrt(M)
    K = int(25/c); h = hc_table(K)
    tot = 0; rows = []
    for k in range(K):
        a = jac(k+1, p)*h[k+1]
        if a == 0: continue
        u = c*(k+1); wt = w(u); tot += a*wt
        bd = Ubest(u)[0] if a < 0 else Lst(u)[0]
        if k < 200: rows.append((k+1, a, round(wt, 3), round(bd, 3)))
    print(p, "c", c, "K", K, "TRUE sum", tot)
    print(rows[:25])
