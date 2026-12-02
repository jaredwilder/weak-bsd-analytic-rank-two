# Rank-three close: explicit scale, independent rational M3 certificates, kernel arithmetic
Date 2026-12-01. Exact target WeierstrassCurve.Affine.Rat.weakBSD remains OPEN. No competition submission.
Builds on prior Claude E13 theta, Mellin, rank-one head/tail and descent, GPT E2605 exact descent, semiprime FE and moment tower.
## Clean named endpoints
FearlessExplicit2605.real_FE, Pmatch: explicit C=2*pi/sqrt(32*2605^2), negative FE, true L-series.
FearlessOddMomentHalf.odd_moment_half: all odd moments reduce to twice half integral.
FearlessExplicitClose.moment_integrable, jet_half, continuation, rank3_of_first_third, order_one_if_first_nonzero, rank3_from_rank_one_theorem. Last is conditional on the explicit analytic-rank-one => algebraic-rank-one implication and H3 != 0, not a proof of either premise.
FearlessMomentGrid.scale_interval, cell_lower, grid_lower, full_lower.
FearlessGeometricMoments.geom1, geom2, shifted_geom2.
FearlessSeriesBracket.series_tail, bracket: all-order coefficient-tail formula and signed monotonic finite series bracket.
FearlessTail3.F_abs, tail_bound; FearlessTailNumeric.uniform_fourier_tail: actual 100000-term tail <= 1/10000 for all t>=1; remote_integral_tail: actual abs log-cubed integral beyond T>=200000 <=1.
FearlessGridClose.positive_third_of_grid and E2605_of_grid_and_rank_one: explicit finite endpoint inequalities imply positivity, with actual tail closed. All these named endpoints use only standard axioms.
FearlessGridWitness: 617 cells, 31 chunks verified by kernel decide, endpoints, contiguity and aggregate lower sum >500000. These prove exact integer arithmetic for supplied data, NOT the transcendental endpoint enclosures or their actual Fourier evaluation. No native_decide axiom used.
## Exact external arithmetic (not fully formalized)
Fearless2605Interval.py: 100000 CM coefficients, 618 nodes, integer fixed-point intervals with Fraction rational exp/log enclosures and exact tail bounds. M3 in [1130630,1252482].
Fearless2605Independent.py: independent coefficient generation by square norm and binary Jacobi symbol; 30000 coefficients, tangent upper bound for negative log-cubed weights, dyadic lower bound for first coefficient and infinite tail. M3 >381415.
FearlessGridWitness.py / json: larger kernel-proven tail bounds (1/10000 and 1), still M3 in [1076428,1306705]. Exact cell lower arithmetic checked in Lean. Remaining formal head tasks: prove rational exp/log enclosures for each node, validate polynomial evaluation against actual CM coefficients, wire list/grid data into positive_third_of_grid. No claim that H3 is itself kernel-clean.
## Classical closure vs Lean
The published Gross-Zagier–Kolyvagin implication analytic rank 1 => algebraic rank 1 implies M1=0: analytic order one would contradict kernel-checked algebraic rank 3. Combined with external rigorous M3>0 and negative FE this yields the classical rank-three conclusion (not novel BSD mathematics). The theorem itself is not imported/proved in Lean. No claim of fully formal E2605 weakBSD. The unrestricted theorem additionally lacks universal continuation and general rank correspondence.
## Failed shots
FearlessCloseUniversalV2 (exit 1): missing universal rapid decay and lower/leading moment laws. FearlessRank3FinalAttempt (exit 1): missing rank-one theorem and formal H3 nonzero. Separate failed probes/monotonicity attempt not in clean manifest. No sorryAx accepted. No original agent files modified.
