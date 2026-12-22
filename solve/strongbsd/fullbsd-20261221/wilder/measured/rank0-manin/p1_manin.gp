\\ P1 of wilder-bsd-rank0-manin-drinfeld: L(E,1)/Omega_E rational on rank-0 curves of conductor <= 200 (Cremona table)
default(realprecision, 60);
cnt = 0; bad = 0; maxden = 0;
forell(e, 11, 200, {
  if (cnt >= 50, break);
  E = ellinit(e[2]);
  if (ellanalyticrank(E)[1] != 0, next);
  if (!(e[1] == ellidentify(E)[1][1]), next);
  L1 = lfun(E, 1);
  Om = E.omega[1] * if (E.disc > 0, 2, 1);
  r = L1 / Om;
  q = bestappr(r, 10^6);
  ok = abs(r - q) < 10^-40;
  if (!ok, bad++);
  maxden = max(maxden, denominator(q));
  cnt++;
  print(e[1], " L/Om=", q, " den=", denominator(q), " ok=", ok, " tors=", elltors(E)[1]);
});
print("CURVES ", cnt, " IRRATIONAL ", bad, " MAX_DENOMINATOR ", maxden);
