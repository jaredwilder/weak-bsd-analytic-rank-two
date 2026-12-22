# WP: Manin–Drinfeld for every E/ℚ, on OpenAI's modularity theorem (the rank-0 rationality wall under fullBSD_Q)

Slug: wilder-bsd-rank0-manin-drinfeld · forged 2026-12-22 by side session c16e2f73 (/thinkbigger alchemy, rounds 2-3).

## 1. Capability

Measured today:
- OpenAI's library proves modularity of every elliptic curve over ℚ with no hypotheses:
  `OAI.NumberTheory.Transcendence.Modularity.EC.ModularityTheorem.assembled` (Proofs/ZetaAndCurvePeriods.lean:974).
  `ModularityTheorem` (GalEC/Statement.lean:26) gives, for every elliptic E/ℚ, a newform f with f.eps = 1 and
  f.a n = E.LFunction n for every n.
- In ALC1c_fullBSD_Q.lean (frozen statement, hash 5253e404f8a29b90, fire gate FIRE), strong BSD over ℚ is that theorem
  plus six named statements. The rank-0 rationality is exactly one of them, `Q2a_hp_symbol_then_manin`.
- The whole proof already proves the following:
  - a good prime p larger than the numerator of Δ;
  - #E(𝔽_p) = p + 1 − a_p > 0, from OpenAI's `RADCOM.Curve.hasse` (OM25f);
  - the integral relation n·L(E,1) = m·Ω, which turns into L(E,1)/Ω ∈ ℚ.
- OpenAI's library has the Petersson pairing (MixedTate/Modular/Pairing.lean), newforms, q-expansions and Hecke sums
  (Newform.lean: `hasSum`, `a_one`, `sum_hecke_eq_zero`). It has no modular symbols and no Manin–Drinfeld. This is the
  capability to build.

## 2. Obstruction

The kernel's goal, from OM25f line 4291 and unchanged in ALC1c:

    ⊢ ∃ Ωf : ℝ, ∃ r1 : ℚ, (L 1).re = r1 * Ωf ∧ ∃ r2 : ℚ, Ωf = r2 * E.period

L(f,1) = 2π ∫_0^∞ f(iy) dy is the period of f over the path {0, i∞}. The path is not closed, so integrality needs
Manin–Drinfeld: (T_p − (p+1)) annihilates the cuspidal class (0) − (∞), and p + 1 − a_p ≠ 0 by Hasse. The real period
of f must then be compared with Ω_E through the modular parametrization, using the Manin constant and the isogeny degree.

## 3. Problem

Construct, for every elliptic curve E over ℚ, with f the newform supplied by `ModularityTheorem.assembled`, a Lean proof
of ∃ Ωf : ℝ, ∃ r1 r2 : ℚ, L(E,1) = r1·Ωf ∧ Ωf = r2·Ω_E. Equivalently, prove L(E,1)/Ω_E ∈ ℚ for all E/ℚ. The proof
discharges `Q2a_hp_symbol_then_manin` inside ALC1c_fullBSD_Q.lean, with the statement hash unchanged.

## 4. Sub-problems

- P1. Measure: for the 50 smallest-conductor curves in LMFDB, check that L(E,1)/Ω_E is rational and that its
  denominator divides (p+1−a_p) times the Manin constant, at the first good prime p.
- P2. Prove the period integral: L(f,1) = 2π ∫_0^∞ f(iy) dy, for a weight-2 newform with trivial character, from
  `Newform.hasSum` and the Mellin transform.
- P3. Prove the Manin identity: (T_p − (p+1))·{0, i∞} = Σ_j {γ_j·0, 0}, with γ_j ∈ Γ₀(N), as an exact finite identity
  of path integrals.
- P4. Prove integrality: the integrals of f over closed Γ₀(N)-paths form a lattice Λ_f, and (p+1−a_p)·L(f,1) ∈ Λ_f ∩ ℝ.
- P5. Prove the comparison: Λ_f ∩ ℝ = r·Ω_E·ℤ with r ∈ ℚ.
- P6. Assemble into `Q2a_hp_symbol_then_manin` inside ALC1c and fire the whole proof.

## 5. Falsifiers

- The route is DEAD IF P1 finds L(E,1)/Ω_E irrational to 30 digits for more than 0 of the 50 curves. That would
  contradict Manin–Drinfeld, so the measurement would be wrong.
- P3 is DEAD IF the Manin identity needs more than 4 Hecke coset terms beyond p + 1 at p = 2 or p = 3 for level N ≤ 50.
  Then P3 is replaced by the Drinfeld torsion argument on J₀(N).
- P5 is DEAD IF the Manin constant is unbounded on the 50 curves (above 2 for any optimal curve). Then the comparison
  carries the constant as an explicit named input.

## 6. Consequence

Discharges `Q2a_hp_symbol_then_manin`. Inside the frozen `fullBSD_Q`, the rationality of L(E,1)/Ω_E becomes a
kernel-checked theorem for every elliptic curve over ℚ, standing on OpenAI's modularity theorem. Strong BSD at rank 0
then reduces to one statement, the p-adic valuation identity `Q2a_rank0_padic_every_p`.

## 7. Goal link

Operator, 2026-12-22: "TAKING EVERYTHING WE ALREADY EARNED TO KERNEL DROP A GENIUS ALCHEMY AND CLAIM THE SOLVE ON STRONG
BSD".
CHAIN: Manin–Drinfeld on OpenAI's modularity -> `Q2a_hp_symbol_then_manin` discharged in ALC1c -> rank-0 strong BSD at
one statement (its p-parts) -> with the twist pairs and the p-adic campaign, THE SOLVE ON STRONG BSD.

## 8. Solved when

- ORE P1 VERIFIED
- LEAN FullBSDQ.Frontier.newform_period_integral HARD
- LEAN FullBSDQ.Frontier.manin_drinfeld_integral HARD
- LEAN FullBSDQ.Frontier.Q2a_hp_symbol_then_manin HARD

## 9. In English: how this serves your goal

You asked: "TAKING EVERYTHING WE ALREADY EARNED TO KERNEL DROP A GENIUS ALCHEMY AND CLAIM THE SOLVE ON STRONG BSD". Two rounds of that alchemy found that
OpenAI's library already proves every elliptic curve over ℚ is modular, with no assumptions, and we put that theorem inside
your whole proof. What sits between it and the rank-0 half of the formula is one classical step, Manin and Drinfeld's 1972
theorem that L(E,1) divided by the real period is a rational number. The library has the ingredients (newforms, their
q-expansions, Hecke sums, the Petersson pairing) but not the theorem. This campaign builds it on top of what is already
there. The Hasse bound it needs is already proved inside your proof. When it lands, the rationality of L(E,1)/Ω becomes a
kernel-checked theorem for every elliptic curve over ℚ, and the rank-0 half of strong BSD rests on one remaining statement.
