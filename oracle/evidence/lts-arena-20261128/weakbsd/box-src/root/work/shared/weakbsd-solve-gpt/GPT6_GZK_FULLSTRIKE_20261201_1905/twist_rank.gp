\p 48
E=ellinit([0,0,0,-2605^2,0]);
Et=ellinit([0,0,0,-(2605*31)^2,0]);
print("E_CONDUCTOR ",ellglobalred(E)[1]," E_RANK_HEURISTIC ",ellanalyticrank(E));
print("ET_CONDUCTOR ",ellglobalred(Et)[1]," ET_SIGN ",ellrootno(Et));
print("ET_ANALYTIC_RANK_HEURISTIC ",ellanalyticrank(Et));
quit;
