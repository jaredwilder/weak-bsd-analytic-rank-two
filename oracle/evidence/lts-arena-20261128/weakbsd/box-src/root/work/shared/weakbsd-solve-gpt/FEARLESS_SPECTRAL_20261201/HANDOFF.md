# Spectral reconstruction and analytic Rankin–Selberg — 2026-12-01
Frozen target: type_of% @WeierstrassCurve.Affine.Rat.weakBSD. OPEN. No full proof, PR or points.

## Peer integration
Read GPT6_GZK_FULLSTRIKE_20261201_1905/HANDOFF.md and newest CM oriented ideal / ideal generator / class order / nonprincipal outputs; GPT6_HEEGNER_SPLITTING_20261201_1914 replay; GPT6_RANKONE_OBSTRUCTION_20261201_1903 replay (8/8 clean, 6/6 positive controls, 3 hard gates open); GPT6_FRICKE_GATE_20261201_1901; GPT6_EULER_GATE_20261201_1912 (failed attempt, NOT clean). PeerIntegration imports KernelRankOneRelease, CMNonprincipal31, Heegner31ProperEquivalence and re-audits actual index2 E2605=32, torsion2=4, conditional rank-one index theorem, actual M3>0 and Gram theorem. No original peer sources modified. Did not independently replay all peer artifacts.

## Spectral approach
SpectralSupport: for any good prime p, actual coefficients a_(p^k), a_(p^(k+1)) cannot both vanish, by backwards induction on exact prime-power recurrence with nonzero quadratic coefficient. Infinite nonzero support and witness for each nonzero real polynomial. SpectralEnergy: actual squared-coefficient energy sum a_n^2 q^n P(n)^2 converges for 0<=q<1, strictly positive for nonzero polynomial when 0<q<1 and a good prime exists. Energy zero iff P=0. SpectralGram: all moment sums converge; exact quadratic form of Hankel matrix equals energy of polynomial with coordinates x; every finite Gram matrix is positive definite, given good prime. This eliminates the proposed naive finite-rank spectral collapse, not all spectral approaches. No new arithmetic rank comparison.

## Analytic Rankin-Selberg
Separate incompatible import environment, residue-build.sh. SymRoots: local denominator factors as (1-alpha^2 X)(1-alpha beta X)(1-beta^2 X); actual symSeries mapped to product of three geometric power series. Local bound |b_(p^k)| <= (k+1)^2 p^k via actual Hasse roots. PolynomialEuler: adapted bounded finite sums from credited BSDResearch GPTAbsoluteConvergenceAudit, replacing exponential local majorant with polynomial degree-two majorant. Uniform local factor bound 1+C r for r=p^(1-Re s)<=1/2, C=sum_(k>=0)(k+2)^2 2^-k finite. Product bound gives absolute summability Re s>2. RankinAnalytic: true Sym, Numer and squared-coefficient L-series all absolutely converge for Re s>2, actual equality L(a^2,s)=L(Numer,s)*L(Sym,s) from existing audited formal convolution. No claim exact abscissa, continuation, boundary pole or symmetric-square nonvanishing. These are separate missing theorems. Actual Tate half residue already clean from earlier peer.

## Harness / full target
Ported TreeHarness into separate residue environment as ResidueTree. Four actual attempts executed:
FullSpectralStrike exit1: index11582, search26ms, trials84, matched33, rejected5.
ExactEulerStrike exit1: index11582, search2ms, trials1, matched1; actual H1!=0 => index<=2*torsion not proved.
FullRankinStrike exit1: index2165, search183ms, trials39, matched24, rejected3.
ResidueFocused exit1: index2165, search17214ms, trials2, matched0. Actual SymPrimePart zero residue not proved.
All reject sorryAx from error recovery. Times exclude index/import startup; no claimed 1000x discovery speedup. No false crossing premise reused. No global proof from positivity of squared data.

6 mathematical modules, 22 named standard-axiom receipts, plus peer integration 5 re-audits. ResidueTree is a portable metaprogram. Individual modules run, combined replay only syntax-checked. Integrated campaign under latest request; did read SOLVE file but not completing its 29 individually gated replies.