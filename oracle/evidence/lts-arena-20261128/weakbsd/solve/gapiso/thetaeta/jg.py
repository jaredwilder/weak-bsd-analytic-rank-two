"""pin (J) prod(1-q^n)^3 = sum (-1)^m (2m+1) q^{m(m+1)/2}   and   (G) prod (1-q^{2n})^2/(1-q^n) = sum q^{k(k+1)/2}
(both after removing the common q^{1/8}); controls: drop the sign in J, square instead of halve in G."""
M=2000
def prodser(factors):
    p=[0]*(M+1); p[0]=1
    for step,power in factors:
        for _ in range(abs(power)):
            if power>0:
                for i in range(M,step-1,-1): p[i]-=p[i-step]
            else:  # divide by (1-q^step): p_i += p_{i-step}
                for i in range(step,M+1): p[i]+=p[i-step]
    return p
J=prodser([(n,3) for n in range(1,M+1)])
G=prodser([(2*n,2) for n in range(1,M//2+1)]+[(n,-1) for n in range(1,M+1)])
def tri(sign):
    t=[0]*(M+1); m=0
    while m*(m+1)//2<=M:
        t[m*(m+1)//2]+=((-1)**m*(2*m+1) if sign=="J" else (2*m+1) if sign=="Jbad" else 1); m+=1
    return t
print("J mismatches",sum(a!=b for a,b in zip(J,tri("J"))),"control",sum(a!=b for a,b in zip(J,tri("Jbad"))))
print("G mismatches",sum(a!=b for a,b in zip(G,tri("G"))),"control",sum(a!=b for a,b in zip(G,tri("J"))))
