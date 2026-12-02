\\ JSPACE r17: E_n symbols from twisted level-32 symbols, Hecke at p=3 (a_3 = 0):
\\ predicted  S(0) + S(1/3) + S(2/3) = a_3 * S(0) = 0  for EVERY n (link 2c, Link2c.hecke_rays).
\\ Pass line: identity exact for n=41 (S(0)=0) AND for control n=17 (S(0)=-4, so S(1/3)+S(2/3)=+4).
default(colors,"no");
E32=ellinit([0,0,0,-1,0]); [M,xp]=msfromell(E32,1);
S(D,r)={my(m=abs(D),s=0); for(a=0,m-1, my(c=kronecker(D,a)); if(c, s+=c*mseval(M,xp,[r+a/m,oo]))); s};
{
foreach([41,17,137,73], n,
  my(s0=S(n,0), s1=S(n,1/3), s2=S(n,2/3));
  print("n=",n,"  S(0)=",s0,"  S(1/3)=",s1,"  S(2/3)=",s2,"  S(0)+S(1/3)+S(2/3)=",s0+s1+s2,
        "   S(1/3)-S(0)=",s1-s0,"  S(2/3)-S(0)=",s2-s0));
}
