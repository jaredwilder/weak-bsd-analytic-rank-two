E=ellinit([0,0,0,-1,0]);
for(i=1,2, d=if(i==1,2605,80755); eps=kronecker(-1,d); [M,s]=msfromell(E,eps); base=if(eps==1,mseval(M,s,[0,oo]),mseval(M,s,[1/4,oo])); v=0; for(b=1,d-1, ch=kronecker(b,d); if(ch, v+=ch*mseval(M,s,[b/d,oo]))); print("D=",d," sign=",eps," base=",base," weighted symbol=",v," ratio=",if(base,v/base,"undefined")));
quit
