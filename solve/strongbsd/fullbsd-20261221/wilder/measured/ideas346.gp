\\ /impossible ideas 3, 4, 6 (12-22) on box2, PARI with Cremona's elldata.
\\ 3: modular degree of the optimal curve (the degree of X0(N) -> E behind the lattice comparison) and L(E,1)/Omega.
\\ 4: Heegner point of a rank-1 curve and its height index: h(P_Heeg)/h(gen) must be a perfect square (Gross-Zagier +
\\    Kolyvagin consistency: P_Heeg is an integer multiple of the generator modulo torsion).
\\ 6: p-adic BSD at good ordinary primes: PARI's ellpadicbsd returns the p-adic analytic Sha (must be 1 here).
default(realprecision, 38);
{
print("== idea 3: modular degree of optimal curves");
foreach(["11a1","37a1","389a1","5077a1"], nm,
  my(s = ellsearch(nm), E = ellinit(s[2]));
  print(nm, " N=", ellglobalred(E)[1], " deg(X0(N)->E)=", ellmoddegree(E)));
print("== idea 4: Heegner points, rank 1");
foreach(["37a1","43a1","53a1","57a1","58a1"], nm,
  my(s = ellsearch(nm), E = ellinit(s[2]), P = ellheegner(E), g = s[3][1], r);
  r = ellheight(E, P) / ellheight(E, g);
  print(nm, " h(Heeg)/h(gen)=", bestappr(r, 10^6), " square=", issquare(round(r)) && abs(r - round(r)) < 10^-20));
print("== idea 6: p-adic BSD, analytic Sha_p");
foreach([["11a1",[3,5,7]],["37a1",[3,5,7]],["389a1",[3,5]]], it,
  my(s = ellsearch(it[1]), E = ellinit(s[2]));
  foreach(it[2], p,
    if (ellap(E, p) % p != 0,
      iferr(my(b = ellpadicbsd(E, p, 6)); print(it[1], " p=", p, " ellpadicbsd=", b),
            err, print(it[1], " p=", p, " ERR ", err)))));
}
