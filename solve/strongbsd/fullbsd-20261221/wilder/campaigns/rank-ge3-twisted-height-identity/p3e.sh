cat > /tmp/p3e.gp <<'X'
default(realprecision,40); default(parisize,4*10^9);
E=ellinit([0,0,1,-7,6]); G=[[0,2],[1,0],[2,0]]; Reg=matdet(ellheightmatrix(E,G)); B=ellbsd(E);
foreach([-3,-4,-7,-40,-47],d, Ed=ellinit(ellminimalmodel(ellinit(elltwist(E,d)))); LD=lfun(Ed,1); S=LD/ellbsd(Ed); L=lfunmul(E,Ed); r=lfun(L,1,3)/6/(B*Reg*ellbsd(Ed)*bestappr(S,10^4)); print("P3 D ",d," ShaD ",bestappr(S,10^4)," ratio ",r));
X
echo '\q' | timeout 1500 gp -q /tmp/p3e.gp
