\\ JSPACE r9 tests: (T1) the twisted level-32 symbol sum S(n) is an INTEGER for every squarefree n (so |S|<1 => S=0);
\\ (T2) S(n)=0 exactly when PARI analytic rank >= 1 (controls both ways); (T3) the cusp table of Gamma0(32) in 1/4 Z.
default(colors,"no");
E32=ellinit([0,0,0,-1,0]);
[M,xp]=msfromell(E32,1);
tw(D)={my(m=abs(D),s=0); for(a=0,m-1, my(c=kronecker(D,a)); if(c, s+=c*mseval(M,xp,[a/m,oo]))); s};
{
my(nonint=0, agree=0, tot=0, zero_r0=0, nz_r2=0, vals=List());
forsquarefree(n=2,160, my(N=n[1]); my(D=coredisc(N)); if(D%4==0 && D/4 != N && D != N, ;);
  my(E=ellinit([0,0,0,-N^2,0]), r=ellanalyticrank(E)[1], s=tw(D), sg=ellrootno(E));
  tot++; if(denominator(s)>1, nonint++);
  if((s==0) == (r>=1), agree++);
  if(r==0 && s==0, zero_r0++); if(r>=2 && s!=0, nz_r2++);
  if(N<=60, listput(vals,[N,D,s,r,sg])));
print("tested n: ", tot, "  non-integer sums: ", nonint, "  (S==0) <=> (rank>=1) agreements: ", agree);
print("rank0 with S=0: ", zero_r0, "   rank>=2 with S!=0: ", nz_r2);
print(Vec(vals));
print("Gamma0(32) cusp symbols {c,oo}+ : ", vector(9,k,my(c=[0,1/2,1/4,3/4,1/8,3/8,5/8,7/8,1/16][k]); [c, mseval(M,xp,[c,oo])]));
}
