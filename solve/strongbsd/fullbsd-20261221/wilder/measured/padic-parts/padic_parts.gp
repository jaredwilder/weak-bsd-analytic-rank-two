\\ p-part statements (ALC1c Q2a_rank0/rank1/rank_ge2_padic_every_p): q = Sha * prod c_p / |tors|^2 at every prime,
\\ i.e. Sha_an := q * |tors|^2 / prod c_p is a perfect-square integer.  Ranks 0 (50 curves), 1 (15), 2 (5), Cremona table.
default(realprecision, 50);
per(E) = E.omega[1] * if (E.disc > 0, 2, 1);
n = [0, 0, 0]; cap = [50, 15, 5]; bad = 0; worst = 0;
forell(e, 11, 800, {
  my(E = ellinit(e[2]), ar, r, Rg, q, sha, c, t);
  if (!(e[1] == ellidentify(E)[1][1]), next);
  ar = ellanalyticrank(E); r = ar[1];
  if (r > 2 || n[r + 1] >= cap[r + 1], next);
  if (#e[3] != r, next);
  Rg = if (r == 0, 1, matdet(ellheightmatrix(E, e[3])));
  q = ar[2] / r! / (per(E) * Rg);
  c = ellglobalred(E)[3]; t = elltors(E)[1];
  sha = q * t^2 / c;
  my(s = round(sha), ok = abs(sha - s) < 10^-25 && s > 0 && issquare(s));
  if (!ok, bad++; print("FAIL ", e[1], " r=", r, " sha_an=", sha));
  worst = max(worst, abs(sha - s));
  n[r + 1]++;
  if (s > 1, print(e[1], " r=", r, " Sha_an=", s));
  if (n == cap, break);
});
print("RANK0 ", n[1], " RANK1 ", n[2], " RANK2 ", n[3], " NOT_SQUARE_INTEGER ", bad, " MAX_ROUNDING ", worst);
