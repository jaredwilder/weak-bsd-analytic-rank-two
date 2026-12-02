\\ JSPACE test T1 (12-02): L(E_n,1) as a twisted sum of level-32 modular symbols (Birch twist formula).
\\ E_n = twist of E32 (y^2=x^3-x) by the quadratic character of Q(sqrt n), discriminant D.
\\ Pass line (pre-registered): sum == 0 EXACTLY for analytic rank 2 (n=34,41,65,137) AND sum != 0 for
\\ analytic rank 0 (n=10, control); sign -1 curves (n=5,13) must also give 0 (forced, control).
default(colors,"no");
E32=ellinit([0,0,0,-1,0]);
[M,xp]=msfromell(E32,1);
tw(D)={my(m=abs(D),s=0); for(a=0,m-1, my(c=kronecker(D,a)); if(c, s+=c*mseval(M,xp,[a/m,oo]))); s};
{
foreach([[40,10],[136,34],[41,41],[65,65],[137,137],[5,5],[13,13],[24,6],[56,14]], v,
  my(D=v[1], n=v[2], E=ellinit([0,0,0,-n^2,0]));
  print("n=",n," D=",D,"  twisted symbol sum = ",tw(D),"   PARI analytic rank = ",ellanalyticrank(E)[1],"  root no = ",ellrootno(E)));
}
