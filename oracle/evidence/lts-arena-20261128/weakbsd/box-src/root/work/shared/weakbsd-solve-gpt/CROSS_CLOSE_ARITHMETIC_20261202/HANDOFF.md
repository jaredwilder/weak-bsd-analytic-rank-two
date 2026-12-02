# Cross-session direct arithmetic strike — 2026-12-02

Pinned FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Ten new compiled modules, 32 named axiom endpoints. Check REPLAY.full.log for actual replay completion; negative probes are excluded.

## New unconditional and conditional theorems
- ArithmeticFrobenius: exact conjugate-to-equal Frobenius transport on actual primes of finite number-field integer rings; fixing-coset lift; prescribed seed/test scalar evaluations at an actual prime **conditional on PrimeRealization** (Chebotarev) and the stated cohomological inputs.
- LocalComparison: explicit derivative correction and finite-singular comparison from the actual derived cocycle; assumes ring-class/Heegner norm/reduction relations, equivariant reduction, torsion-free correction subgroup, and full square-Frobenius relation on the reduced geometric group. These are explicit hypotheses, not established here.
- ResidualFrob / ResidualFrobPoint: all actual geometric 3-torsion fixed by squared Frobenius at l=11 mod12, b nonzero. Does not prove Frob²=-[l] on arbitrary points or 3-division lifts.
- FiniteTriplingPoly / FiniteTriplingGroup: geometric tripling surjectivity in algebraically closed fields with 2 nonzero, including the relevant finite characteristics. Reuses previous tripling coordinate method and genuinely removes characteristic-zero requirement.
- FiniteKummer / ActualFiniteKummer: actual additive Kummer isomorphism of squared-Frobenius fixed points modulo 3 onto geometric 3-torsion; no assumed local Kummer isomorphism. Finite fixed group proven by polynomial roots.
- E2605LocalKummer: specialize to reduction of integral short model y²=x³-2605²x for all l=11 mod372 prime. This is the short model over ZMod l, not yet identified in Lean with the local completion reduction homomorphism of the minimal model.
- KummerReductionNaturality: equivariant reduction transports the global fixed point Kummer evaluation to the actual local evaluation. Full Frobenius characteristic equation not needed for this identity; actual local completion reduction and equivariance remain to be constructed.

## Other agents incorporated
RankTwoSelmerHardWall: actual rank-three continuous rational Kummer image over K71 cannot fit any two-generated F3 subspace; peer 5-module replay passed.
ActualTwoCurveFrontier: true E80755 nonvanishing, all-index twist coefficient relation, curve-level twist isomorphism over K31, analytic product order one or three. Peer replay passed; actual number-field L-factorization is not yet a theorem. -71 companion analytic nonvanishing not established.
Cyclic Frobenius agent has new prime-zeta asymptotic modules; no general Chebotarev existence theorem imported.

## Direct attempts
negative/DirectRankTwo.lean: applied the actual peer rank-two sufficiency theorem, exact? failed, exit 1.
negative/DirectUniversal.lean: exact? suggested the original admitted weakBSD theorem; exit 0 but sorryAx, rejected.
Neither is production or a proof. No PR submitted.

## Remaining hard wall
For E2605, prove analytic H1 != 0 implies the actual rational Kummer image lies in a <=2-dimensional F3 subspace. The new local results cannot create a nonzero Heegner seed or a rank bound. Missing: normalized algebraic modular parametrization and Heegner height/analytic identity; actual class-field norm/reduction relations and prime realization; seed saturation or a suitable prime detecting it; global reciprocity/Selmer control. For the local comparison above, full geometric Frobenius relation and actual reduction compatibility are still explicit missing inputs. Unrestricted higher-rank weak BSD is strictly separate.

## Final replay receipt
Job 75e7d5ecbd completed exit 0. Ten modules rebuilt, 32 endpoints audited, 20 source checks passed (13 own plus 7 direct peers). Only propext, Classical.choice, Quot.sound. No full transitive dependency rebuild claimed.
