# WP-bsd-period-anchor-integral - the newform's real symbols against the curve's real-period integral

Campaign: `oracle/evidence/solve-strongbsd-20261221` (frozen `fullBSD_Q`, head `S5_141g_fullBSD_Q`, line S).
STAND ON, DO NOT REPEAT: FF46a/b (vault line) built the Manin constant inside the proof and reduced its E-side to
`generator_real_periods_rational`; S5_141g proved the old anchor from this one; ALC1t/ALC1w hold the Manin identity
and Manin-Drinfeld integrality; S5Period.re_ratio_rat already makes every ratio of two real symbols rational.

## 1. Capability

A kernel-checked bridge from the modular side to the curve side of the period: for every elliptic curve C over Q and
its newform f, a Gamma0(N) modular symbol whose real part is a rational multiple of the curve's real-period integral
2 * integral of `realPeriodIntegrand`. Measured today: in the whole reachable library plus the head's 200+ lemmas,
`WeierstrassCurve.period` appears in exactly 2 facts and neither ties it to a symbol (receipt
`oracle/frontier_formalizer/work/offense-front/20261223-s5dossier/DOSSIER_S5_140a_fullBSD_Q.needs.md`); the links
query finds 21 of 36 pairs of this wall's objects held together by no fact, among them Gamma0 ~ period and
Forms ~ period (receipt `oracle/evidence/solve-strongbsd-20261221/logs/S5_links2.txt`). Every proof route the
Formalizer has (engine, descent, premises, aimed volley, forge) stands at this wall: 0 of 4 walls closed.

## 2. Obstruction

The symbol side is fully built: `period_link` gives L(1) = symbol S f, `Newform.period_eq` gives the newform period
as a symbol, and the S5Period lemmas give rational ratios between symbols. The curve side is fully built:
`S5_period_eq` gives period = u * 2 * integral of `realPeriodIntegrand` with u a positive rational. What no fact
supplies is the comparison between the two lattices: the image of H1(X0(N), Z) under integration of f(tau) d tau
against the period lattice of C. Classically that is the pullback of the Neron differential along the modular
parametrization X0(N) -> C (phi^* omega = c * 2 pi i f(tau) d tau, with the Manin constant c rational). OpenAI's
modularity theorem gives the newform but no parametrization map, so the comparison has to be built from the
period data, never assumed.

## 3. Problem

Construct, for every elliptic C over Q and its newform f (a_n = C.LFunction n, eps = 1), either a proof that every
Gamma0(N) symbol of f has zero real part, or an element gamma1 of Gamma0(N) and a rational q1 with
Re(symbol gamma1 f) != 0 and Re(symbol gamma1 f) = q1 * 2 * integral of C.realPeriodIntegrand - as the Lean theorem
`FullBSDQ.Frontier.period_anchor_integral`, character-identical to the kernel's lifted statement
`need_Q2a_period_anchor_integral` in
`oracle/frontier_formalizer/work/offense-front/20261223-s5lift141/S5_141g_fullBSD_Q.needs.lean`.
Determine the smallest set of comparison inputs (one per Gamma0(N) generator, or one in total) from which the
statement follows, and build each from the period lattice.

## 4. Sub-problems

- P1 (measured): for 11a1, 37a1 and 389a1, compute Re(symbol gamma f) on the Gamma0(N) generators and
  2 * integral of realPeriodIntegrand to 40 digits; the ratio is rational with a denominator that divides a small
  power of 2 (the Manin constant data). Moves the capability: names the exact rational and the generator to use.
- P2 (Lean): the real-period integral equals the real period of C's lattice: 2 * integral of realPeriodIntegrand
  = Omega+ of the lattice of C over R (the integral of dx / (2y + a1 x + a3) over the identity component).
- P3 (Lean): the lattice comparison: there is a rational c with Re(symbol gamma f) in c * Z * Omega+ for every gamma
  in Gamma0(N) - FF46's `generator_real_periods_rational`, stated on the generators and lifted to Gamma0(N) through
  the cocycle law `Global.cocycle`.
- P4 (Lean): assemble P2 + P3 + S5Period.re_ratio_rat into `period_anchor_integral` and graft it into S5_141g through
  `offense_fire` (base S5_141g_fullBSD_Q), the head owing 3.

## 5. Falsifiers

- The problem is DEAD IF P1 finds, for any of 11a1 / 37a1 / 389a1, a generator whose real symbol is nonzero and whose
  ratio to 2 * integral of realPeriodIntegrand has no rational fit with denominator < 10^6 at 40 digits
  (|ratio - a/b| > 1e-30 for every b < 10^6: the statement would be false as written).
- P3 is DEAD IF the lifted statement quantifies the rational over all curves before choosing the generator (the
  FF46 lesson: `manin_constant_ratio` over an arbitrary u was false standalone).
- The route is DEAD IF the kernel proves the first disjunct (all real symbols zero) for 11a1: then the dichotomy is
  being met vacuously and the anchor carries no content there.

## 6. Consequence

Discharges `Q2a_period_anchor_integral` in S5_141g: the whole proof of strong BSD over Q drops from 4 obligations to
3 (p-part at bad primes, the Gross-Zagier-Kolyvagin twist identity, rationality at rank >= 2), and the same theorem
discharges FF46's `generator_real_periods_rational` on the vault line, so two of the three lines lose this wall at
once.

## 7. Goal link

Operator, 2026-12-23: "CONTINUE TO USE EXACTLY THE FRONTIER FORMALIZER IN ITS *LATEST* FORM ALWAYS FOR THE FULL PROOF.
DO NOT CHECK IN TO ASK QUESTIONS BECAUSE THERE IS LITERALLY ONLY ONE. FULL. GOAL." and "Yes, go at the anchor".
CHAIN: period_anchor_integral -> `Q2a_period_anchor_integral` discharged in S5_141g -> the whole proof owes 3 ->
the same theorem closes FF46's E-side input -> strong BSD over Q (frozen `fullBSD_Q`).

## 8. Solved when

- METRIC p1_ratio_rational >= 1
- METRIC bridge_period_anchor_integral >= 1
- LEAN FullBSDQ.Frontier.period_anchor_integral HARD

## 9. In English: how this serves your goal

You asked: "CONTINUE TO USE EXACTLY THE FRONTIER FORMALIZER IN ITS *LATEST* FORM ALWAYS FOR THE FULL PROOF", and then
"Yes, go at the anchor". The whole proof of strong BSD over the rationals now owes four statements, and the
Formalizer has shown, with its own dossier and links query, that one of them is a single missing bridge: the
modular form's periods on one side, the elliptic curve's real period on the other, and no theorem anywhere connecting
them. Every other piece around it is already proved inside your proof. This campaign builds that bridge from the
period lattice, the way Manin and Drinfeld did, instead of assuming it. When it lands, your proof drops from four
open statements to three, and the vault line loses the same wall in the same stroke.
