\\ points on E: y^2 = x^3 - p^2 x as images of small points on the 2-isogenous E': Y^2 = X^3 + 4 p^2 X
\\ dual isogeny: x = Y^2/(4X^2), y = Y(4p^2 - X^2)/(8X^2)
cls(q) = core(numerator(q) * denominator(q));
{
foreach([313, 353, 257], p,
  E = ellinit([0,0,0,-p^2,0]);
  E2 = ellinit([0,0,0,4*p^2,0]);
  v = ellratpoints(E2, 60000);
  seen = Map();
  for (j = 1, #v,
    Pt = v[j];
    if (Pt[1] == 0 || Pt[2] <= 0, next);
    X = Pt[1]; Y = Pt[2];
    Q = [Y^2/(4*X^2), Y*(4*p^2 - X^2)/(8*X^2)];
    if (!ellisoncurve(E, Q), print("not on curve"); next);
    if (Q[1] == 0 || Q[1] == p, next);
    c = [cls(Q[1]), cls(Q[1] - p)];
    if (!mapisdefined(seen, c), mapput(seen, c, 1); print(p, " class ", c, " pt ", Q));
  );
);
}
