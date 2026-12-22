default(realprecision,45); default(parisize,12*10^9);
E=ellinit([0,0,1,-7,6]); print("gp ",version());
L3=lfun(E,1,3)/6; Om=E.omega[1]*(if(E.disc>0,2,1));
P=[[0,2],[1,0],[2,0]]; Reg=matdet(ellheightmatrix(E,P));
print("Lstar ",L3," Om ",Om," Reg ",Reg," gr ",ellglobalred(E)[3]," tors ",elltors(E)[1]);
c=L3/(Om*Reg); print("c ",c," recon ",bestappr(c,10^6)," err ",abs(c-bestappr(c,10^6)));
n=0; forstep(d=-8,-200,-1, if(n<3 && isfundamental(d), Ed=ellinit(elltwist(E,d)); v=lfun(Ed,1); if(abs(v)>10^-20, n++; Lk=lfun(lfunmul(E,Ed),1,3)/6; q=Lk/(Om*Reg*v); print("D ",d," LD1 ",v," cK ",q," err ",abs(q-c)))));
