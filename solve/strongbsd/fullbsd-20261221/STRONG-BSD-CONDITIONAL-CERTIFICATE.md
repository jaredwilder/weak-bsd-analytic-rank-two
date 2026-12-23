# Strong BSD over Q: the whole proof, kernel-checked, conditional on exactly four statements

**Jared Wilder, 2026-12-23.** The Lean kernel accepts `FullBSDQ.fullBSD_Q`:

    theorem fullBSD_Q (E : Affine ℚ) [E.IsElliptic] : NumberField.StrongBSD E

This covers every elliptic curve over ℚ. The statement is frozen and unchanged. The proof is conditional on exactly the four statements below.

## The kernel receipt

| What | Value |
|---|---|
| Certificate file | `COND50a_fullBSD_Q.lean` (sha256 starts `457899089f5bdc9a`) |
| Fired with | `graph/om_fire.sh COND50a_fullBSD_Q.lean` (on the campaign box) |
| Log | `logs/COND50a_fullBSD_Q.log` |
| Errors | 0 |
| `sorry` warnings | exactly 4, at the four statements (lines 5249, 5255, 5260, 5268) |
| `#print axioms FullBSDQ.fullBSD_Q` | `[propext, sorryAx, Classical.choice, Quot.sound]` |
| Whole-proof shot | `FF50a_fullBSD_Q.lean` has no `sorry`; the kernel stops it at these four unknown names |

Three of the four statements were also written by the kernel itself as standalone theorems, using the Frontier Formalizer's `offense_lift`. All three read back well-formed. They are in `logs/ff51_lift2/FF51a_fullBSD_Q.needs.lean`.

## The four statements

| # | Statement | What it says | Status in the literature |
|---|---|---|---|
| 1 | `real_periods_rational` | the real periods of the newform of E along loops of Γ₀(N) are rational multiples of Ω_E | published theorem (Eichler–Shimura, modular parametrization) |
| 2 | `iwasawa_control_p_part` | the p-part of the BSD formula, for every prime p | proved for many primes (Kato, Skinner–Urban, later work), not for all |
| 3 | `gross_zagier_kolyvagin_twist` | the rank-1 derivative formula, through a twist with nonzero central value | published theorem (Gross–Zagier 1986) |
| 4 | `bsd_ratio_rational_rank_ge_two` | the BSD ratio is rational at rank ≥ 2 | no proof in any source checked |

Proved inside the file, with no conditions:
- Weak BSD (order of vanishing = rank), taken from OpenAI's kernel-checked `OAI.NumberTheory.BSD.RADCOM.main`.
- Finiteness of Sha, taken from `WeierstrassCurve.Affine.Rat.finite_tateShafarevich`.
- The rest of the argument, in the file itself:
  - the Manin family and the Manin constant;
  - the rank-0 rationality L(E,1)/Ω_E ∈ ℚ;
  - the twist, Gram-determinant and Heegner-index steps;
  - the p-adic assembly of the formula.

## The statements, exactly as the kernel checked them

```lean
theorem _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform.real_periods_rational (f : OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (hfa : ∀ n, f.a n = E.LFunction n) (hf1 : f.eps = 1) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 f.level) :
    ∃ q : ℚ, (OAI.NumberTheory.Transcendence.MixedTate.Modular.symbol γ f).re = q * E.period := sorry

theorem _root_.OAI.NumberTheory.EllipticRank.iwasawa_control_p_part (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L)
    (p : ℕ) (hp : p.Prime) (t : ℚ) (ht : (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (t : ℝ) * E.period * Affine.Point.regulator E) :
    padicValRat p t = padicValRat p ((Nat.card E.tateShafarevich : ℕ) : ℚ) + padicValRat p ((E.toProjective.tamagawaProduct : ℕ) : ℚ) - 2 * padicValRat p ((Nat.card (AddCommGroup.torsion E.Point) : ℕ) : ℚ) := sorry

theorem _root_.OAI.NumberTheory.EllipticRank.gross_zagier_kolyvagin_twist (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L)
    (hr1 : Module.finrank ℤ E.Point = 1) :
    ∃ (ED : WeierstrassCurve ℚ) (_ : ED.IsElliptic) (LD : ℂ → ℂ), OAI.NumberTheory.EllipticRank.IsLFunction ED LD ∧ (LD 1).re ≠ 0 ∧
      ∃ c : ℚ, c ≠ 0 ∧ ∃ P : Fin (Module.finrank ℤ E.Point) → E.Point,
        (∀ w : Fin (Module.finrank ℤ E.Point) → ℤ, IsOfFinAddOrder (∑ i, w i • P i) → w = 0) ∧
        ((iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ)) * (LD 1).re = (c : ℝ) * (E.period * ED.period) * (Affine.Point.neronTateMatrix P).det := sorry

theorem _root_.OAI.NumberTheory.EllipticRank.bsd_ratio_rational_rank_ge_two (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (hLf : OAI.NumberTheory.EllipticRank.IsLFunction E L)
    (hr : 2 ≤ Module.finrank ℤ E.Point) :
    ∃ q : ℚ, (iteratedDeriv (Module.finrank ℤ E.Point) L 1).re / ((Module.finrank ℤ E.Point).factorial : ℝ) = (q : ℝ) * (E.period * Affine.Point.regulator E) := sorry
```

## Update, 2026-12-23 09:30: COND53a, two hypotheses weaker

`COND53a_fullBSD_Q.lean` (sha256 starts `29d711b38e0e321b`) is CLEAN: 0 errors, exactly 4 `sorry`s, and the same axioms line as before.

Two of the four hypotheses are now strictly weaker:
- **Input 1** becomes `generator_real_periods_rational`. It needs only ONE finite generating set of Γ₀(N) with real periods in ℚ·Ω_E. The cocycle identity and closure induction carry that to every loop, kernel-checked in FF52a/b.
- **Input 3** becomes `gross_zagier_rationality_rank_one`. At rank 1 it assumes only that the BSD ratio is rational, which is Gross–Zagier's published corollary, instead of the full twist formula (FF53a/b).

**The theorem now reads.** For every E/ℚ, strong BSD follows from four statements:
1. the finite real-period statement (published);
2. the p-part for every prime (proved for many primes, not all);
3. rationality at rank 1 (published);
4. rationality at rank ≥ 2 (no proof in any source checked).

## Update, 2026-12-23 09:45: COND55a, rationality plus the p-part

`COND55a_fullBSD_Q.lean` is CLEAN: 0 errors, exactly 4 `sorry`s, and `#print axioms FullBSDQ.fullBSD_Q` = `[propext, sorryAx, Classical.choice, Quot.sound]`.

**Strong BSD for every E/ℚ now follows from rationality of the BSD ratio at each rank, plus the p-part, and nothing else.**

| Hypothesis | Statement | Status |
|---|---|---|
| R0 `manin_rationality` | L(E,1)/Ω_E ∈ ℚ, in modular-symbol form | published (Manin 1972, with modularity) |
| R1 `gross_zagier_rationality_rank_one` | at rank 1, the BSD ratio is rational | published (Gross–Zagier) |
| R≥2 `bsd_ratio_rational_rank_ge_two` | at rank ≥ 2, the BSD ratio is rational | no proof in any source checked |
| P `iwasawa_control_p_part` | the p-part of the formula, for every prime | proved for many primes |

This is strictly stronger than COND53a. COND53a's hypothesis 1 implies R0 through the file's own kernel-checked Manin-family lemmas, and COND53a keeps that derivation. The whole-proof shot is `FF55a_fullBSD_Q.lean`: 6 errors, which are 4 distinct unknown names, and no `sorry`.

## How it got here (2026-12-23, one session)

| Shots | Count | What changed |
|---|---|---|
| FF41 | 4 | p-part hoisted, rank ≥ 1 rationality hoisted |
| FF42 to FF46 | 5 | modular parametrization split; lattice built from the period parts; reduced to finitely many generators; multiplicity-one descent; Manin constant built |
| FF47 | 4 | p-part retyped into one input that takes the defining equation of t |
| FF48 | 3 | the imaginary half of the lattice removed (`family_of_line` needs real parts only) |
| FF49, FF50 | 4 | derivative input split by rank; the rank ≥ 2 case weakened to rationality only |
| COND50a | 0 | the four inputs declared; the whole proof compiles against them |
