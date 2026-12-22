# WP: the rank ≥ 3 twisted height identity (the wall under fullBSD_Q at rank ≥ 3)

Slug: wilder-bsd-rank-ge3-twisted-height-identity · forged by the Obligation Master, 2026-12-21, /solve strong-BSD run.

## 1. Capability

Measured today: the frozen strong-BSD theorem compiles in the real environment with 11 named holes and nothing else
(logs/T36a_fullBSD_Q.log, sha 18058bac). Every positive rank's leading coefficient is already kernel-written as a cofactor
value g(1) (L = (z−1)^r·g near 1; logs/K11_fullBSD_Q.log) and re-aimed onto OpenAI's RADCOM.independent points
(logs/V4_fullBSD_Q.log); the twisted decoupling trailing(L·L_D) = trailing(L)·L_D(1) is kernel-checked at every positive
rank (N2–N4, meromorphicTrailingCoeffAt_mul). The capability that should exist: an explicit twisted height identity at
rank 3, on the smallest rank-3 curve over ℚ, 5077a1 : y² + y = x³ − 7x + 6 (conductor 5077, three independent points).

## 2. Obstruction

At rank r ≥ 3 even the function-field picture needs r-fold shtuka cycles (Yun–Zhang), and over ℚ there is no geometric
object whose self-intersection gives L'''. 5077a1 has no CM, so the Hecke route of the rank-2 campaign is closed: the
L-function is that of a weight-2 newform of level 5077, and its third derivative has no known closed form. The only lever is
measurement plus structure: the Gram determinant of the three RADCOM points is kernel-reduced to index² · Reg
(Gram_rk_plan), so the identity is one rational number per twist, which can be measured to high precision first.

## 3. Problem

Construct, for E = 5077a1 and an imaginary quadratic discriminant D < 0 with L(E^D, 1) ≠ 0, a rational number c and a proof
that L'''(E_K, 1) / 3! = c · Ω(E) · Reg(E) · L(E^D, 1), where K = ℚ(√D) and L(E_K, s) = L(E, s) · L(E^D, s); and show that
for every such D, c · |E(ℚ)_tors|² equals |Sha(E)| · ∏ c_ℓ up to a factor whose p-adic valuation is ≤ 0 for all p ≥ 5.

## 4. Sub-problems

- P1. Measure L'''(5077a1, 1), Ω, Reg (three generators) and L(5077a1^D, 1) for the first five admissible D to 40 digits
  (PARI/GP `lfun`, `ellbsd`, `ellsaturation`), and identify c by rational reconstruction; record denominators.
- P2. Kernel-state the rank-3 specialization of the twisted decoupling for 5077a1 (from the N4 mechanism).
- P3. Search for a structural form of L'''(E_K,1): a sum over Heegner/CM data of K of triple height-like terms whose
  measured value matches P1 to 30 digits.
- P4. Prove the P3 form for 5077a1 at one D.

## 5. Falsifiers

- The twisted-identity route is DEAD IF the P1 quotient fails rational reconstruction with denominator ≤ 10^6 at 40 digits
  for 3 or more of the 5 admissible D.
- P3 is DEAD IF no candidate form with at most 4 terms matches P1 to better than 10^-20 after 50 searched forms.
- The problem is DEAD IF c varies with D beyond the Artin-formalism factor by more than 10^-25 relative error.

## 6. Consequence

Closes `GZ_on_OAI_points_r3` for the curve it covers: the first rank-3 curve with a proved rational leading coefficient.
Every higher rank uses the same decoupling, so a working rank-3 form is the template for r ≥ 3.

## 7. Goal link

Operator, 2026-12-21: "optimize on the parents sessions behavior - this time on taking the shortest route to the full proof"
and "THE FULL PROOF."
CHAIN: rank-3 twisted height identity for 5077a1 -> the N4 twisted decoupling at r = 3 -> GZ_on_OAI_points_r3 discharged
inside fullBSD_Q -> the frontier drops by one wall -> THE FULL PROOF.

## 8. Solved when

- ORE P1 VERIFIED
- LEAN FullBSDQ.Frontier.E5077_twisted_height_identity HARD
- LEAN FullBSDQ.Frontier.E5077_rank3_leading_rational HARD

## 9. In English: how this serves your goal

You asked for "the shortest route to the full proof", and the full proof has to cover every rank. Today every rank from
three upward is reduced on the kernel to one twisted identity of the same shape as the rank-two one, through the
decoupling the parent already proved for all positive ranks. This campaign aims at the smallest rank-three curve that
exists, 5077a1. It first measures the rational number the identity must produce, to forty digits and across five
twists, so the attack has a real target. Then it searches for the formula's shape and proves it for that curve. If it
lands, rank three stops being a blank wall, the same template carries to every higher rank, and the frontier of your
full proof loses its second wall.
