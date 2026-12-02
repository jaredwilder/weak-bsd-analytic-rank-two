\\ small points on y^2 = x^3 - p^2 x, sorted by canonical height; prints x,y (y>0)
{
foreach([137,257,313,353,457,761], p,
  E = ellinit([0,0,0,-p^2,0]);
  v = ellratpoints(E, 20000);
  w = select(P -> P[2] > 0, v);
  w = vecsort(w, P -> ellheight(E, P));
  print(p, " npts=", #w, " ", w[1..min(6, #w)]);
  if (#w >= 2, print(p, " regdet(first two)=", matdet(ellheightmatrix(E, [w[1], w[2]]))));
);
}
