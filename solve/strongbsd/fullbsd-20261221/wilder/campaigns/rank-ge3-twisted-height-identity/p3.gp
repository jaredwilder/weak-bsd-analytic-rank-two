default(realprecision,30); default(parisize,8*10^9);
E=ellinit([0,0,1,-7,6]); Ed=ellinit(elltwist(E,-7)); L=lfunmul(E,Ed);
for(k=0,3, print("D -7 deriv ",k," ",lfun(L,1,k)));
print("ELD rank-ish analytic order of E^-7: ", lfunorderzero(Ed));
print("E order: ", lfunorderzero(E));
