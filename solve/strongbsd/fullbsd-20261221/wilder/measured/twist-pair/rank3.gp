\\ /impossible avenue A (12-22): the rank >= 2 statements at RANK 3 - twist pair and p-part, Cremona rank-3 curves.
\\ q = L'''(E,1)/3! / (Omega*Reg); first fundamental D < 0 prime to N with L(E^D,1) != 0: qD = L(E^D,1)/Omega_D;
\\ Sha_an = q*|tors|^2/prod c_p must be a perfect-square integer (the p-part statement at every prime).
default(realprecision, 40);
per(E) = E.omega[1] * if (E.disc > 0, 2, 1);
names = ["5077a1", "11197a1", "11642a1", "12279a1", "13766a1"];
bad = 0; n = 0;
{
for (i = 1, #names, my(s = ellsearch(names[i]), E, ar, r, Rg, q, D = 0, Ed, qD, sha, ok);
  if (#s < 3, print(names[i], " not in table"); next);
  E = ellinit(s[2]); ar = ellanalyticrank(E); r = ar[1];
  if (r != 3 || #s[3] != 3, print(names[i], " r=", r, " gens=", #s[3]); next);
  Rg = matdet(ellheightmatrix(E, s[3]));
  q = ar[2] / r! / (per(E) * Rg);
  forstep (d = -3, -200, -1, if (isfundamental(d) && gcd(d, ellglobalred(E)[1]) == 1,
      Ed = ellinit(ellminimalmodel(ellinit(elltwist(E, d))));
      if (ellanalyticrank(Ed)[1] == 0, D = d; break)));
  qD = if (D, lfun(Ed, 1) / per(Ed), 0);
  sha = q * elltors(E)[1]^2 / ellglobalred(E)[3];
  ok = abs(q - bestappr(q, 10^8)) < 10^-25 && D && abs(qD - bestappr(qD, 10^8)) < 10^-25
       && abs(sha - round(sha)) < 10^-25 && round(sha) > 0 && issquare(round(sha));
  if (!ok, bad++); n++;
  print(names[i], " r=3 D=", D, " q=", bestappr(q, 10^8), " qD=", bestappr(qD, 10^8), " q*qD=", bestappr(q*qD, 10^12),
        " Sha_an=", round(sha), " ok=", ok));
}
print("RANK3 ", n, " NOT_RATIONAL_OR_NOT_SQUARE ", bad);
