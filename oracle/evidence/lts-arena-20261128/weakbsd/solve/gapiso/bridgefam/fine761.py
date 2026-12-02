"""fine761.py: would a base-r staircase (both sides) certify p? lower: sum_i (2i+1) l^2 e^{-u r^(i+1)}/u ,
upper: sum_i (2i+1) l^2 e^{-u r^i}/u, l = log r, r = 2^(1/m) (float feasibility only)."""
import math, sys
from explore import hc_table, jac
p = int(sys.argv[1]); m = int(sys.argv[2])
M = 2*(4*p)**2; c = 2*math.pi/math.sqrt(M)
l = math.log(2)/m; r = 2**(1/m)
def low(u):
    return sum((2*i+1)*l*l*math.exp(-u*r**(i+1)) for i in range(2000))/u
def upp(u):
    return sum((2*i+1)*l*l*math.exp(-u*r**i) for i in range(2000))/u
K = int(sys.argv[3]); h = hc_table(K+1)
S = 0; P = 0; N = 0
for k in range(K):
    a = jac(k+1, p)*h[k+1]
    if a == 0: continue
    u = c*(k+1)
    S += a*(low(u) if a > 0 else upp(u))
print(p, "m", m, "K", K, "S", S)
