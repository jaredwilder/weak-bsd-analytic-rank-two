\\p 50
E=ellinit([0,0,0,-2605^2,0]);
P=[[-1805,79800],[99405,31330200],[-18605/9,1945900/27]];
print("ON_CURVE=",vector(3,i,ellisoncurve(E,P[i])));
H=matrix(3,3,i,j,ellheight(E,P[i],P[j]));
print("HEIGHT_MATRIX=",H);
print("DETERMINANT=",matdet(H));
print("EIGENVALUE_RECON=",polrootsreal(charpoly(H)));
quit;
