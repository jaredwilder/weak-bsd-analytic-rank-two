cat > /tmp/p1.gp <<'X'
default(realprecision,50); default(parisize,8*10^9);
E=ellinit([0,0,1,-7,6]);
G=[[0,2],[1,0],[2,0]]; Reg=matdet(ellheightmatrix(E,G));
B=ellbsd(E);
n=0;
forstep(d=-3,-200,-1, if(n<5 && isfundamental(d), Ed=ellinit(elltwist(E,d)); if(ellrootno(Ed)==1, LD=lfun(Ed,1); if(abs(LD)>10^-20, L=lfunmul(E,Ed); c=lfun(L,1,3)/6/(B*Reg*LD); n++; print("P1 D ",d," c ",c," bestappr ",bestappr(c,10^6)," err ",abs(c-bestappr(c,10^6)))))));
print("Reg ",Reg); print("bsdconst ",B); print("tors ",elltors(E)[1]);
X
echo '\q' | gp -q /tmp/p1.gp
