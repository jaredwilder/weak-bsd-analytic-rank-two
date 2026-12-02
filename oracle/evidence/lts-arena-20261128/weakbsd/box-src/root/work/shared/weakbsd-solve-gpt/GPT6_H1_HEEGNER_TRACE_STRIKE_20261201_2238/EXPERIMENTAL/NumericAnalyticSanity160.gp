default(realprecision,160);
E=ellinit([0,0,0,-6786025,0]);
print("PREC=",default(realprecision));
print("Lprime=",lfun(E,1,1));
print("Lthird=",lfun(E,1,3));
