\\ JSPACE test: E34 coefficients = chi_136(n) * E32 coefficients for gcd(n,34)=1, and a_n(E34)=0 when 2|n or 17|n.
default(colors,"no");
E32=ellinit([0,0,0,-1,0]); E34=ellinit([0,0,0,-34^2,0]);
A=ellan(E32,3000); B=ellan(E34,3000);
bad=0; for(n=1,3000, my(t=if(gcd(n,34)==1, kronecker(136,n)*A[n], 0)); if(t!=B[n], bad++));
print("mismatches over n<=3000: ", bad);
print("root numbers E32, E34: ", ellrootno(E32), " ", ellrootno(E34), "   kronecker(136,-1) = ", kronecker(136,-1));
print("L''(E34,1)/2 = ", lfun(E34,1,2)/2, "   L(E34,1) = ", lfun(E34,1));
