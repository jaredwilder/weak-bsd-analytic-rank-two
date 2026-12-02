\\p 80
E=ellinit([0,0,0,-6786025,0]);
print("N=",ellglobalred(E)[1]);
print("ellanalyticrank=",ellanalyticrank(E));
print("Lprime=",lfun(E,1,1));
print("Lthird=",lfun(E,1,3));
