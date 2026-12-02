\\ Which primes n = 1 mod 8 (covered by P41_En_analytic_package, sign +1) are rank 0 / rank 2; S = twisted symbol sum.
default(colors,"no");
E32=ellinit([0,0,0,-1,0]); [M,xp]=msfromell(E32,1);
tw(D)={my(m=abs(D),s=0); for(a=0,m-1, my(c=kronecker(D,a)); if(c, s+=c*mseval(M,xp,[a/m,oo]))); s};
{
forprime(p=2,400, if(p%8==1, my(E=ellinit([0,0,0,-p^2,0]), r=ellanalyticrank(E)); print(p, "  an.rank ", r[1], "  S = ", tw(p), "  leading ", r[2])));
}
