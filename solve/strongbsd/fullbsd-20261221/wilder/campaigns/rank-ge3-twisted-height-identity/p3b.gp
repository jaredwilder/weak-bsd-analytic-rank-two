default(realprecision,40);
E=ellinit([0,0,1,-7,6]);
foreach([-3,-4,-7,-40,-47,-55],d, Ed=ellinit(ellminimalmodel(ellinit(elltwist(E,d)))); v=lfun(Ed,1); r=v/ellbsd(Ed); print("D ",d," N ",ellglobalred(Ed)[1]," L/(Om*prod c/tors^2) ",r," recon ",bestappr(r,10^4)," err ",abs(r-bestappr(r,10^4))));
