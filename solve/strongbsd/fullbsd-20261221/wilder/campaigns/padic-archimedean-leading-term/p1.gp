E=ellinit([0,0,0,-1156,0]); G=[[-16,120],[-2,48]];
print("VER ",version()," ONCURVE ",[ellisoncurve(E,g)|g<-G]," TORS ",elltors(E)," TAM ",elltamagawa(E)," N ",ellglobalred(E)[1]);
H=ellheightmatrix(E,G); print("REG ",matdet(H)," OMEGA ",E.omega[1]," LD2 ",lfun(lfuncreate(E),1,2)/2);
forprime(p=5,99,if(p%4==1&&p!=17,R=ellpadicregulator(E,p,12,G);print("P ",p," VREGP ",valuation(R,p)," REGP ",R)));
forprime(p=5,99,if(p%4==1&&p!=17,iferr(B=ellpadicbsd(E,p,6);print("PBSD ",p," ",B),e,print("PBSDERR ",p," ",e))));
