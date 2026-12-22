default(realprecision,30);
E=ellinit([0,0,1,-7,6]); n=0;
forstep(d=-121,-300,-1, if(isfundamental(d), Ed=ellinit(ellminimalmodel(ellinit(elltwist(E,d)))); if(ellrootno(Ed)==1, v=lfun(Ed,1); if(abs(v)>10^-15, r=v/ellbsd(Ed); s=bestappr(r,10^3); n++; print("D ",d," Sha_an ",s," err ",abs(r-s))))));
print("count ",n);
