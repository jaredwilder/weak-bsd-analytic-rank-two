# WP: the exact p-part of the BSD leading term (the wall Q2a under fullBSD_Q)

Slug: wilder-bsd-padic-archimedean-leading-term · forged by the Obligation Master, 2026-12-21, /solve strong-BSD run.

## 1. Capability

Measured today: the frozen strong-BSD theorem compiles with 11 named holes (logs/T36a_fullBSD_Q.log, sha 18058bac); the
p-part hole is `Q2a_bsd_leading_formula`: q = |Sha|·∏c_ℓ / |E(ℚ)_tors|², with q the rational leading quotient, so given
rationality the whole remaining content is the p-adic valuations of q at every prime. Kernel-checked already: the
valuation algebra halg (v_p of the BSD rational splits as v_p|Sha| + v_p∏c − 2v_p|tors|; logs/Z1_fullBSD_Q.log) and Sha
finite (OpenAI Rat.finite_tateShafarevich). The capability that should exist: the exact p-part for a rank-2 curve at all
good ordinary p ≥ 5 below 100, on Jared Wilder's CM curve E34 : y² = x³ − 1156x.

## 2. Obstruction

At rank r ≥ 2 the Iwasawa main conjecture plus Schneider/Perrin-Riou gives the p-adic leading term
L_p^(r)(E,1)/(r!·𝓔_p·Reg_p) with the exact valuation, but it says nothing about the archimedean quotient
L^(r)(E,1)/(r!·Ω·Reg∞) unless the two are compared, and Reg_p ≠ 0 is itself open for r ≥ 2 in general. For CM curves
Rubin's main conjecture holds at every p ≥ 3 (an Iwasawa theory over ℚ(i)), which removes the first obstruction on E34
and leaves only the comparison and Reg_p ≠ 0.

## 3. Problem

Construct, for E34 and every prime 5 ≤ p < 100 of good ordinary reduction, a proof that v_p(q) = v_p(|Sha(E34)|) +
v_p(∏c_ℓ) − 2·v_p(|E34(ℚ)_tors|), where q ∈ ℚ is the rational leading quotient supplied by the rank-2 campaign
(wilder-bsd-rank2-twisted-height-identity); that is, show for all such p the p-adic and archimedean leading terms
have equal valuation, with Reg_p(E34) ≠ 0 verified at each p.

## 4. Sub-problems

- P1. Measure for each good ordinary 5 ≤ p < 100: Reg_p(E34) (PARI `ellpadicregulator`), L_p''(E34, 1) (`ellpadicL`),
  𝓔_p, and the predicted v_p; record which p have Reg_p ≠ 0 and whether the p-adic BSD quotient matches the
  archimedean q from the rank-2 campaign's P1.
- P2. State in Lean the p-adic regulator and the comparison statement for one p, citing Rubin's CM main conjecture as a
  named input.
- P3. Prove Reg_p(E34) ≠ 0 for every p in range by an explicit p-adic height computation (finite, checkable).
- P4. Prove the comparison at one p (p = 5 if ordinary), then all p < 100.

## 5. Falsifiers

- The comparison route is DEAD IF the measured p-adic quotient L_p''/(2·𝓔_p·Reg_p) and the archimedean q disagree in
  valuation at 2 or more ordinary primes p < 100 (the comparison would then be false as stated).
- P3 is DEAD IF Reg_p(E34) = 0 to precision O(p^20) at more than 0 ordinary primes p < 100 (then that p needs another route).
- The problem is DEAD IF fewer than 5 good ordinary primes in [5, 100) exist for E34.

## 6. Consequence

Discharges `Q2a_bsd_leading_formula` for E34 at all good ordinary p < 100: with the rank-2 campaign, the first rank-2 curve
with its BSD leading term proved up to finitely many primes; the remaining p become a finite list, not a wall.

## 7. Goal link

Operator, 2026-12-21: "optimize on the parents sessions behavior - this time on taking the shortest route to the full proof"
and "THE FULL PROOF."
CHAIN: p-adic/archimedean comparison for E34 -> Q2a_bsd_leading_formula discharged at all good ordinary p < 100 ->
with the rank-2 identity, strong BSD for E34 up to finitely many primes -> THE FULL PROOF.

## 8. Solved when

- ORE P1 VERIFIED
- LEAN FullBSDQ.Frontier.E34_padic_regulator_ne_zero HARD
- LEAN FullBSDQ.Frontier.E34_pPart_good_ordinary HARD

## 9. In English: how this serves your goal

You asked for "the shortest route to the full proof". The full proof needs two things at rank two: that the leading
number is rational, which the rank-two campaign attacks, and that its prime factors are exactly those of the Sha size, the
Tamagawa numbers and the torsion, which this campaign attacks. On your curve E34 the hardest part of the second question
is already known, because it has complex multiplication and Rubin's main conjecture applies to it. What is left is a
comparison between the p-adic and the real leading numbers, and a check that the p-adic regulator is not zero. This
campaign measures both at every good ordinary prime below one hundred before proving anything, so it aims at real
numbers. If it lands together with the rank-two campaign, E34 becomes the first rank-two curve whose full leading term is
proved prime by prime, and the third wall of your full proof becomes a finite list of primes.
