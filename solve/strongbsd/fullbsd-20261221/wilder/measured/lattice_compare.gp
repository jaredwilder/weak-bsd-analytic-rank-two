\\ Lattice comparison (lem:compare) measured with PARI modular symbols (12-22): msfromell gives the plus modular symbol
\\ of E normalized to integer values on the period lattice of E. If {0, oo}^+ evaluated there equals L(E,1)/Omega_E
\\ times a fixed rational, the newform's real periods are a rational multiple of Omega_E on that curve.
default(realprecision, 38);
per(E) = E.omega[1] * if (E.disc > 0, 2, 1);
{
foreach(["11a1","14a1","15a1","17a1","19a1","37a1","389a1","5077a1"], nm,
  my(E = ellinit(ellsearch(nm)[2]), M, xpm, s0, L1, ratio);
  [M, xpm] = msfromell(E, 1);
  s0 = mseval(M, xpm, [0, oo]);
  L1 = lfun(E, 1) / per(E);
  ratio = if (s0 == 0, "s0=0 (rank>0: symbol vanishes, as it must)", bestappr(L1 / s0, 10^8));
  print(nm, " {0,oo}^+ = ", s0, " L(E,1)/Omega = ", bestappr(L1, 10^8), " ratio = ", ratio));
}
