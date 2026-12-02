default(parisize,400000000);
foreach([53,61,13],n,E=ellinit([0,0,0,-n^2,0]);P=ellheegner(E);print(n," ",P," oncurve ",ellisoncurve(E,P)));
