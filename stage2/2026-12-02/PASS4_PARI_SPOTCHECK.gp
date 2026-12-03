\\ Independent 2026-12-02 Pass 4 PARI/GP analytic-rank spot check
\\ Real curves E_n: y^2 = x^3 - n^2*x (no hypothetical L function)
v=[3,5,11,13,17,41,137,257,353,761];
for(i=1,#v,
  n=v[i];
  E=ellinit([0,0,0,-n^2,0]);
  print(Str(n, " ", ellanalyticrank(E)[1]));
);
