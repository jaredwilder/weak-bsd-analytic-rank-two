foreach([5,13,29,37,53,61],n,E=ellinit([0,0,0,-n^2,0]);r=ellanalyticrank(E);print(n," analytic rank ",r[1],"  L^(r)(1)/r! = ",r[2]));
