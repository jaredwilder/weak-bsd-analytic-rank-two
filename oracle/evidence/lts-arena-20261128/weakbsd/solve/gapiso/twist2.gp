\\ JSPACE test T2: the 136 symbols {a/136, oo}^+ of the level-32 form, chi_136(a), grouped by value.
default(colors,"no");
E32=ellinit([0,0,0,-1,0]);
[M,xp]=msfromell(E32,1);
[Mm,xm]=msfromell(E32,-1);
m=136; D=136;
{
my(vals=Map());
for(a=0,m-1, my(c=kronecker(D,a)); if(c, my(v=mseval(M,xp,[a/m,oo]), w=mseval(Mm,xm,[a/m,oo]));
  print1(a,":",c,":",v,":",w,"  ")));
print();
print("plus sum ", sum(a=0,m-1, kronecker(D,a)*mseval(M,xp,[a/m,oo])));
print("minus sum ", sum(a=0,m-1, kronecker(D,a)*mseval(Mm,xm,[a/m,oo])));
print("level-32 symbol values at a/8, a/4, a/2, 0: ", vector(8,a,mseval(M,xp,[(a-1)/8,oo])), " ", mseval(M,xp,[0,oo]));
}
