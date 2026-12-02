\\ E41 = y^2 = x^3 - 41^2 x : rank-2 candidate covered by the estate's En_family_coeff_sqfree (n%4=1).
default(colors,"no");
E=ellinit([0,0,0,-41^2,0]);
print("conductor ", ellglobalred(E)[1], "  root ", ellrootno(E), "  an.rank ", ellanalyticrank(E)[1]);
P=[-9,120]; Q=[841,24360];
print("on curve ", ellisoncurve(E,P), ellisoncurve(E,Q), "  regulator ", matdet(ellheightmatrix(E,[P,Q])));
print("torsion ", elltors(E)[2]);
print("L''(1)/2 = ", lfun(E,1,2)/2, "   L(1) = ", lfun(E,1));
print("small points ", ellratpoints(E,2000));
