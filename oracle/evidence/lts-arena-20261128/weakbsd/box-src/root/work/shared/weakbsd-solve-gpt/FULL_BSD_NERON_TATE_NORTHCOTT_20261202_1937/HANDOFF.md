# Dec 2 2026 genuine arithmetic NT height positivity definiteness from true Northcott

Pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean v4.33.1, REPLAY.full.log independently exit0, four modules and eight named axiom-audited endpoints [propext,Classical.choice,Quot.sound]. Source SHA256 pins passed.

TrueEllipticHeightNorthcott.lean: ACTUAL number field K, native j1728 E_b(K) point P, h(P)=Height.logHeight(P.xRep). Actual Option(x-coordinate) finite fibers for P=0 and P.some ±y; real NumberField.finite_setOfPred_logHeight₁_le; proves for all real B, set {P | naive h(P)≤B} finite, no assumed Northcott for elliptic group.
FiniteDoublingOrbitTorsion.lean: genuine finite orbit of x→x+x in any abelian group gives a nonzero INTEGER k with k • P=0, kernel checked.
ActualNeronTateZeroIffTorsion.lean: if hhat(P)=0, all 2^n P lie in bounded-height finite set; repeated orbit yields actual integer torsion; NO assumed Mordell-Weil/height theorem.
ActualNeronTateDefiniteness.lean: hhat(P)=0 IFF ∃k:ℤ, k≠0 and k • P=0; hhat(P)>0 IFF actual non-torsion. This proves true canonical height positive definiteness on EVERY y²=x³−bx actual number-field elliptic group for b≠0, not just numerical experiments.

Normalized Gross-Zagier convention and actual K31 curve model are in adjacent FULL_BSD_NERON_TATE_GZ_NORMALIZED_20261202_1948. Global Gross–Zagier formula / Kolyvagin Selmer rank theorem still not formalized.
