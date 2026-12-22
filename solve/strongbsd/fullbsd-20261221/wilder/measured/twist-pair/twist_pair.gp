\\ Twist-pair measurement (ALC1c holes Q2a_rank1_twist_pair / Q2a_rank_ge2_twist_pair), rank 1 and rank 2 curves.
\\ For each E: q = L^(r)(E,1)/r! / (Omega*Reg) ; for the first fundamental D (|D| <= 200) coprime to N with L(E^D,1) != 0:
\\ qD = L(E^D,1)/Omega_D ; product = q*qD.  All three must be rational (bestappr to 10^-30).
default(realprecision, 50);
per(E) = E.omega[1] * if (E.disc > 0, 2, 1);
reg(E, G) = matdet(ellheightmatrix(E, G));
n1 = 0; n2 = 0; bad = 0;
forell(e, 11, 800, {
  my(E = ellinit(e[2]), ar, r, q, D, Ed, LD, qD, ok, Rg);
  if (!(e[1] == ellidentify(E)[1][1]), next);
  ar = ellanalyticrank(E); r = ar[1];
  if (r == 1 && n1 >= 15, next); if (r == 2 && n2 >= 5, next); if (r == 0 || r > 2, next);
  Rg = if (#e[3] == r, reg(E, e[3]), 0);
  if (Rg == 0, next);
  q = ar[2] / r! / (per(E) * Rg);
  D = 0;
  forstep (d = -3, -200, -1, if (isfundamental(d) && gcd(d, ellglobalred(E)[1]) == 1,
      Ed = ellinit(ellminimalmodel(ellinit(elltwist(E, d))));
      if (ellanalyticrank(Ed)[1] == 0, D = d; break)));
  if (D == 0, next);
  LD = lfun(Ed, 1); qD = LD / per(Ed);
  ok = abs(q - bestappr(q, 10^8)) < 10^-30 && abs(qD - bestappr(qD, 10^8)) < 10^-30;
  if (!ok, bad++);
  if (r == 1, n1++, n2++);
  print(e[1], " r=", r, " D=", D, " q=", bestappr(q, 10^8), " qD=", bestappr(qD, 10^8), " q*qD=", bestappr(q*qD, 10^12), " ok=", ok);
  if (n1 >= 15 && n2 >= 5, break);
});
print("RANK1 ", n1, " RANK2 ", n2, " NOT_RATIONAL ", bad);
