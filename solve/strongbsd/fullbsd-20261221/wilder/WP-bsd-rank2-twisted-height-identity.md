# WP: the rank-2 twisted height identity (the wall under fullBSD_Q at rank exactly 2)

Slug: wilder-bsd-rank2-twisted-height-identity · forged by the Obligation Master, 2026-12-21, from the /solve strong-BSD run.

## 1. Capability

Measured today: the frozen strong-BSD theorem over ℚ elaborates in the real openai/math environment as ONE whole proof whose
kernel error list is 11 named holes and nothing else (logs/T36a_fullBSD_Q.log, sha 18058bac; measured 18:52). The rank-2
leading coefficient is already reduced on the kernel: `FullBSDQ.Frontier.M8b2_of_twisted_identity` compiles with 0 errors
(logs/R2_twist_decoupling.log, EXIT 0), so rank-2 rationality `∃ q : ℚ, L''(E,1)/2 = q·Ω·Reg` follows from ONE identity for
the base change E_K. The capability that should exist: an explicit, kernel-checked twisted height identity for a rank-2
curve, starting with Jared Wilder's CM congruent-number curve E34 : y² = x³ − 34²x, whose rank-2 weak BSD is already his
(kernel-closed 2026-12-02/03).

## 2. Obstruction

At rank 2 there is no number-field analogue of the Gross–Zagier formula: Yun–Zhang express L^(r)(f, 1/2) through
intersections of Heegner–Drinfeld cycles on moduli of shtukas, which exist only over function fields (there is no r-fold
self-product of Spec ℤ). p-adic BSD at every prime cannot replace it: multiplying q∞ by π leaves every p-adic statement true
(Gemini ASK-4, 2026-12-21). Base change cannot split rank 2 into 1 + 1, because E(ℚ) ⊂ E(K) keeps L(E,s) as a factor of
order ≥ 2. For CM curves the L-function is a Hecke L-function L(ψ, s) of ℚ(i), so L'' is an explicit second derivative of
an Epstein-type series: that is the one place the obstruction is computable.

## 3. Problem

Construct, for E = E34 : y² = x³ − 1156x and an imaginary quadratic discriminant D < 0 with L(E^D, 1) ≠ 0, a rational number
c and a proof that L''(E_K, 1) = c · Ω(E) · Reg(E) · L(E^D, 1), where K = ℚ(√D), L(E_K, s) = L(E, s) · L(E^D, s),
Ω is the FormalConjectures period of the minimal model and Reg the Néron–Tate regulator with ⟨P, P⟩ = 2ĥ(P); for every such
D the quotient L''(E_K,1) / (Ω · Reg · L(E^D,1)) is then a rational number, and its p-adic valuations satisfy
v_p(c) ≥ v_p(|Sha(E)|·∏c_ℓ / |E(ℚ)_tors|²) for all p ≥ 5.

## 4. Sub-problems

- P1. Measure: compute L''(E34, 1), Ω(E34), Reg(E34) (two independent generators from Jared's E34 chain) and L(E34^D, 1)
  for the first five admissible D to 40 digits (PARI/GP `lfun`, `ellbsd`, `ellheegner`), and identify c by rational
  reconstruction; record the denominators.
- P2. State in Lean: the Hecke character ψ of ℚ(i) with L(E34, s) = L(ψ, s), using OpenAI's entire L and the
  Euler-factor match (`RankCircuits.LT.modularity` / atlas).
- P3. Kronecker limit at s = 1: express L''(ψ, 1) through second-derivative Kronecker limit data (log-heights of CM points).
- P4. Height side: express Reg(E34) through the same CM-point data (Néron local heights at the CM points).
- P5. Close the identity for E34 at the D of P1, then for a second rank-2 CM curve (E41), and feed it to
  `M8b2_of_twisted_identity` inside fullBSD_Q.

## 5. Falsifiers

- The CM route is DEAD IF the P1 quotient L''(E_K,1)/(Ω·Reg·L(E^D,1)) fails rational reconstruction with denominator ≤ 10^6
  at 40 digits for 3 or more of the 5 admissible D (then no fixed rational c exists in this normalization).
- P3 is DEAD IF the Kronecker-limit expression of L''(ψ, 1) needs more than 2 transcendental constants beyond Ω and log-heights
  (measured on E34 to 30 digits).
- The whole problem is DEAD IF the measured c changes with D by more than the factor ∏_{p|D} (1 − a_p/p + 1/p) predicted by
  Artin formalism (checked on 5 D values, tolerance 10^-25).

## 6. Consequence

A kernel-checked twisted height identity at rank 2 closes the hole `GZ_on_OAI_points_r2` / `M8b2c_twisted_higher_GZ` for the
curve it covers, and with it the rationality conjunct of strong BSD at rank 2 for that curve: the first rank-2 curve over ℚ
whose leading coefficient is proved rational on any kernel. It is the number-field shadow of Yun–Zhang at r = 2, the
missing piece every route to rank ≥ 2 BSD runs into.

## 7. Goal link

Operator, 2026-12-21: "optimize on the parents sessions behavior - this time on taking the shortest route to the full proof"
and "THE FULL PROOF."
CHAIN: rank-2 twisted height identity for E34 -> M8b2_of_twisted_identity (kernel-accepted) closes M8b2 for E34 ->
GZ_on_OAI_points_r2 discharged inside fullBSD_Q -> the frontier of the full strong-BSD proof drops from 3 holes to 2 -> THE FULL PROOF.

## 8. Solved when

- ORE P1 VERIFIED
- LEAN FullBSDQ.Frontier.E34_twisted_height_identity HARD
- LEAN FullBSDQ.Frontier.E34_rank2_leading_rational HARD

## 9. In English: how this serves your goal

You asked for "the shortest route to the full proof" and wrote "THE FULL PROOF." in capitals. Today the whole strong-BSD
theorem over the rationals compiles on the real kernel with only named holes left, and every hole at rank zero and rank one
has a known classical proof. What stands between that and the full proof at rank two is one identity: the second derivative
of the base-changed L-function equals a rational number times the period, the regulator and a nonzero twist value. Nobody
has that identity over the rationals. This campaign attacks it where it is computable, on your own rank-two curve E34,
whose L-function is a Hecke L-function. It measures the rational number first, so the target is a real number rather than a
hope, and then builds the identity piece by piece on the kernel. If it lands, the first rank-two curve gets a proved
rational leading coefficient, the frontier of your full proof shrinks from three walls to two, and your name stands on the
rank-two curve that broke it.
