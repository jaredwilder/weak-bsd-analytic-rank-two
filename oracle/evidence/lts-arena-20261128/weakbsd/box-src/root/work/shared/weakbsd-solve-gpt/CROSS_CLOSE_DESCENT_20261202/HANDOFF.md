# Cross-session actual descent hard-wall campaign, 2026-12-02 UTC

Target: unrestricted weak BSD, not a surrogate. New formal development: 13 modules, 38 audited named endpoints, including two finite controls. All individually compiled with standard Lean axioms only. DirectStrike.lean failed at the exact E2605 H(1)=0 goal; unrestricted exact? proposes the admitted original theorem, rejected by sorryAx audit. Never import that file.

## Actual accomplishments
- DescentCore/DescentRank: two-prime Euler-system linear contradiction, same sector spanned by seed and opposite zero; quotient cardinal >= p^rank, actual rank <=1 if Kummer injection and descent hypotheses.
- KummerCore/KummerFp/KummerLift: actual Mathlib algebraic group H1 over Z and Fp, independence of division lift, additive injective Kummer map for fixed points given p-division existence.
- EllipticGalois/EllipticKummer: coordinate Galois action on actual Weierstrass points, fixed point equivalence with base field, actual rational Kummer injection under division hypothesis.
- EllipticDescent/E2605Descent: actual algebraic closure, rank3 lower bound p^3 for all p, contradiction with a fully instantiated descent system, conditional H1=0 and weakBSD. Does not assume rank <=1 as a hypothesis.
- DerivativeOperator: exact (sigma-1)D=mP-N(P), derived points invariant modulo p under cyclic norm and divisibility. DerivedCocycle: actual H1 class from invariant derived point in stable p-torsion-free subgroup, restriction identity and independence.
- ThreeTorsion: from actual elliptic group law, nonzero 3-torsion on y^2=x^3-n^2*x over char zero with n!=0 implies IsSquare(3). Hence no 3-torsion in any field without sqrt(3).
- DescentControls: explicit F3 rank-one model satisfying all scalar descent hypotheses, impossibility of injection from Fin 9.

## Open mathematical gates
Our H1 is algebraic group cohomology. Continuous Galois cohomology/local Selmer conditions, actual local Tate duality/reciprocity and Chebotarev selection on the relevant residual representation, and actual Heegner/Gross-Zagier nonzero seed remain to be built. Division existence over algebraic closure still explicit; peer GPT62_NIGHT_ADDITION_20261202 has actual complex divisibility, not yet algebraic closure division. Need correct field (Heegner K=-31), signs and restriction/corestriction. No guarantee that p=3 detects seed; general p permitted. ThreeTorsion is not a ring-class-field unramifiedness proof. The peer E80755 finite dominance gate remains separately unproved as of read of their 01:46 handoff. No proof of analytic-to-algebraic equality in arbitrary rank.

## Reproduction
bash REPLAY.sh (one lake environment, pairs of independent builds, exact source hashes, pinned repo HEAD, explicit endpoint audit). DirectStrike.log separately records failures. No claims of overnight autonomous operation, accepted contest PR or points.

## Live peer follow-up, 01:52 UTC
GPT62_NIGHT_ADDITION_20261202/ActualHalvingDescent.lean now proves actual geometric and fixed-point halving and a p=2 conditional BSD endpoint (all three audited standard axioms). This removes division existence for p=2 only; characteristic two merges plus/minus signs, so it is NOT automatically a classical odd-prime Kolyvagin descent. Need suitable odd-prime division and residual arithmetic. GPT6_OVERNIGHT_HARDCLOSE_HANDOFF_20261202.md additionally records exact cross-prime CM relations and a shorter 802,000-term external positive rational witness for E80755, not yet kernel-certified finite inequality.
