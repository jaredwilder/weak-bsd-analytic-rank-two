# Exact frontier for next attack
The previous release BSD_CM31_GLOBAL_PRODUCT_20261204 proves actual native
quadratic base-change L-series identity, continuation and rank >=3 over K31,
together with derivative-zero iff rational E2605 weak BSD (TrueRankGate.lean).

The current release removes the analytic modularity and period-normalization
premises in the old CMTraceMap.lean candidate. The endpoint
BSDTwist.normalized_nonconstant_map gives an actual nonconstant invariant
complex point map with the exact existing Hecke-7 identity. The complex scale
is constructed from the Gaussian period generator P and nonzero Gauss factor.
It is not a proof of rational/algebraic descent of the parametrization.

The prior exact target is
GPT6HardGZK.E2605_weakBSD_iff_actual_low_level_X0_32_CM_period_zero:
  WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine
    ↔ lowLevelE32H1Integral = 0

Direct attack: prove lowLevelE32H1Integral=0.
Geometric attack: construct arithmetic model for normalized map, prove actual
CM Galois descent/reciprocity and the exact height identity or use the known
rank-one contradiction via fully formalized Gross-Zagier/Kolyvagin descent.
The Hecke-7 identity alone does not supply these.
No numerical rounding, rank-one theorem assumption or unsupported zero claim.
