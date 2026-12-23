\\ /impossible 12-22. A: the rank >= 2 statements on the first RANK-4 curve 234446a1 (twist pair + analytic Sha).
\\ B: the period link (lem:mellin piece 2): F(iy) = sum a_n/n exp(-2 pi n y) -> L(E,1) as y -> 0+ (F = Eichler integral).
default(realprecision, 30);
default(parisizemax, 2^31);
per(E) = E.omega[1] * if (E.disc > 0, 2, 1);
{
print("== B: period link");
foreach(["11a1","14a1","15a1","19a1"], nm,
  my(E = ellinit(ellsearch(nm)[2]), L1 = lfun(E, 1), a = ellan(E, 60000), F);
  foreach([0.01, 0.003, 0.001], y,
    F = sum(n = 1, #a, a[n] / n * exp(-2 * Pi * n * y));
    print(nm, " y=", y, " F(iy)=", F, " L(E,1)=", L1, " diff=", F - L1)));
print("== A: rank 4");
my(s = ellsearch("234446a1"), E = ellinit(s[2]), ar = ellanalyticrank(E), r = ar[1], Rg, q, D = 0, Ed, qD, sha);
print("234446a1 analytic rank ", r, " gens ", #s[3]);
if (r == 4 && #s[3] == 4,
  Rg = matdet(ellheightmatrix(E, s[3]));
  q = ar[2] / r! / (per(E) * Rg);
  forstep (d = -3, -100, -1, if (isfundamental(d) && gcd(d, ellglobalred(E)[1]) == 1,
      Ed = ellinit(ellminimalmodel(ellinit(elltwist(E, d))));
      if (ellanalyticrank(Ed)[1] == 0, D = d; break)));
  qD = if (D, lfun(Ed, 1) / per(Ed), 0);
  sha = q * elltors(E)[1]^2 / ellglobalred(E)[3];
  print("234446a1 r=4 q=", bestappr(q, 10^8), " D=", D, " qD=", bestappr(qD, 10^8), " q*qD=", bestappr(q*qD, 10^10),
        " Sha_an=", sha, " square=", issquare(round(sha)) && abs(sha - round(sha)) < 10^-15));
}
