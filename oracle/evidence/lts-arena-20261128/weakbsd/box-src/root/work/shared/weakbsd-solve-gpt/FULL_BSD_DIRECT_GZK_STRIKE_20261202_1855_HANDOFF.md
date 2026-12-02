# Dec 2 2026 direct BSD hard wall: TRUE elliptic point height geometry, not a surrogate map

Pinned actual FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1. Independent REPLAY.full.log exited0; 9 compiled modules 19 #print axioms endpoints only [propext,Classical.choice,Quot.sound], 100% source SHA256 pins.

1. CanonicalHeightDirect: constructs genuine normalized limit for any 2-degree dynamical height with bounded doubling error, exact scaling and bounded error.
2. ActualWeierstrassCanonicalHeight: actual Stoll Weierstrass addSubMap projective height canonical limit, not yet native elliptic.
3. ActualAddSubCoordinates, ActualAddSubGroupLaw: verifies exact actual elliptic point P±Q secant formulas, both true sym2 coordinate identities.
4. ShortAddSubMapEvaluation, ActualEllipticGroupAddSubMap: algebraic identity addSubMap(E_b)(sym2x(P,Q)) = (x_P-x_Q)^2 sym2x(P+Q,P−Q) for genuine points of y²=x³−bx with different x.
5. ActualEllipticHeightGroupBridge, TrueShortNaiveHeight, TrueEllipticApproxParallelogram: true native elliptic point naive log height and uniform approximate parallelogram with different x.

Direct ORIGINAL BSD negative target attempted in negative/ActualFullCloseDirect.lean and .FAIL.log. No direct H1=0 or universal weakBSD kernel proof. Positive source release excludes negative file. Subsequent FULL_BSD_DIAGONAL_HEIGHT_20261202_1922 removes the unequal-x restriction entirely, then FULL_BSD_NERON_TATE_20261202_1928 constructs true canonical Néron–Tate height and bilinear pairing. Reproduce bash REPLAY.sh from this directory.
