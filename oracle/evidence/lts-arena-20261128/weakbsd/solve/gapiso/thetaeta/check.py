"""theta-eta wall, numeric pin (jspace step 5).
Claim A (product -> sum): f32 = q prod (1-q^{4n})^2 (1-q^{8n})^2 equals
   sum_{m,k>=0} (-1)^m (2m+1) q^{((2m+1)^2+(2k+1)^2)/2}      [eta(4z)^3 * eta(8z)^2/eta(4z)]
Claim B (sum -> E32): that coefficient at n equals a_n(E32) for y^2=x^3-x (read from pari.txt if present).
Negative control: flip the sign rule (-1)^m -> +1; it must FAIL claim A."""
import sys
M=int(sys.argv[1]) if len(sys.argv)>1 else 3000
prod=[0]*(M+1); prod[1]=1
def mul_factor(poly,step,power):
    for _ in range(power):
        for i in range(M,step-1,-1):
            poly[i]-=poly[i-step]
for n in range(1,M//4+1): mul_factor(prod,4*n,2)
for n in range(1,M//8+1): mul_factor(prod,8*n,2)
def theta(sign=True):
    t=[0]*(M+1); m=0
    while (2*m+1)**2//2<=M:
        k=0
        while True:
            e=((2*m+1)**2+(2*k+1)**2)//2
            if e>M: break
            t[e]+=((-1)**m if sign else 1)*(2*m+1); k+=1
        m+=1
    return t
t=theta(); bad=theta(False)
print("claim A  mismatches:",sum(1 for n in range(M+1) if prod[n]!=t[n]),"of",M+1)
print("control  mismatches:",sum(1 for n in range(M+1) if prod[n]!=bad[n]),"(must be > 0)")
print("first coeffs",[(n,prod[n]) for n in range(1,40) if prod[n]])
try:
    ap=[int(x) for x in open(sys.argv[2]).read().split()]
    print("claim B  mismatches vs PARI ellan:",sum(1 for n in range(1,len(ap)+1) if n<=M and ap[n-1]!=prod[n]),"of",min(len(ap),M))
except Exception as e:
    print("claim B skipped:",e)
