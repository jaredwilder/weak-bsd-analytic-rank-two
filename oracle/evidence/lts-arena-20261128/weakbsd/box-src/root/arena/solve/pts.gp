default(parisize,200000000);
forstep(n=53,61,8,E=ellinit([0,0,0,-n^2,0]);r=ellrank(E);print(n," rank ",r[1]," pts ",r[4]));
