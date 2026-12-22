\\ P1 of WP-bsd-rank2-twisted-height-identity: measured leading term of E34 (Obligation Master, 2026-12-21)
default(realprecision, 60);
E = ellinit([0,0,0,-1156,0]);
print("conductor ", ellglobalred(E)[1], "  disc ", E.disc, "  torsion ", elltors(E)[1]);
r = ellrank(E); print("rank bounds ", r[1], " ", r[2], "  points ", r[4]);
P = r[4]; R = matdet(ellheightmatrix(E, P));
print("analytic rank ", ellanalyticrank(E)[1]);
L2 = lfun(E, 1, 2) / 2;
c = ellbsd(E);
print("L''(1)/2   = ", L2);
print("ellbsd c   = ", c);
print("Reg (PARI) = ", R);
sha = L2 / (c * R); print("Sha_an = L''(1)/2 / (c*Reg) = ", sha);
print("Tamagawa ", elltamagawa(E), "  Omega(PARI period E.omega[1]) ", E.omega[1]);
