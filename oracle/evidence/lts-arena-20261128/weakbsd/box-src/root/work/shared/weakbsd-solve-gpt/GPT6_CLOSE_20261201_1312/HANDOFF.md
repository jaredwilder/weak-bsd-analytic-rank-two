# GPT-6 cross-agent weakBSD close campaign — December 1, 2026

FROZEN ORIGINAL TARGET: `type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
STATUS: **UNSOLVED**. No full-target Lean kernel proof, no PR, no points, no prize. Latest attempt `WholeOriginalTry.lean` exits 1 with universal high-rank moment walls. Source commit pinned `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean `4.33.1`.
Latest strongest **restricted** target: `WeierstrassCurve.Affine.NumberField.WeakBSD (W 2605).toAffine` for actual E2605 `y²=x³-2605²x`, whose true Mordell–Weil rank is EXACT 3 via independently credited `FearlessClose2605Upper.rank_three`.
CANONICAL SHARED: `/root/work/shared/weakbsd-solve-gpt`. This new lane lives in `GPT6_CLOSE_20261201_1312/`. Claude arena alias same shared directory on the box.

## Lay of land: independently credited agent work
- Claude/GPT original rank-three descent: `FearlessClose2605Upper.rank_three`, signed Kummer squareclass quotient cardinal32, torsion cardinal4, rank3. CLEAN standard axioms.
- Other-agent semiprime FE: `FearlessSemiprimeFE`, `FearlessSemiprimeRank3.E2605_pair`, `FearlessSquarefreeCoeff`, genuine actual elliptic Euler coefficients and signed self-dual FE, sign -1. CLEAN.
- Other-agent explicit heat scale: `FearlessExplicit2605.C=2π/sqrt(32·2605²)`, `F(t)=Σ_{n≥1} a_n exp(-C n t)`, exact L-series agreement via Mellin transform, `FearlessExplicit2605.Pmatch`, CLEAN.
- Other-agent Mellin analytic engine and real integration: `FearlessClaudeJet`, `FearlessExplicitClose.moment_integrable`, `FearlessOddMomentHalf.odd_moment_half` (odd moments whole = twice t>1 half), CLEAN.
- Other-agent rational interval certificate: `/root/work/shared/weakbsd-solve-gpt/Fearless2605Interval.py` (Fraction and 10^35 fixed-point, NOT Lean kernel). `K=100000`, 618 panels, positive enclosure `1130630 ≤ M3(C) ≤ 1252482`. This lane independently RERAN it; output is byte-for-byte identical, `interval_independent_replay.json`. Several other agents obtained independent positive enclosures, including GPT H8/H16 and formal scale bound. Another agent verified 100000/100000 Euler coefficients against PARI, with exact match and checksum.
- Publish credit to the authors of all preceding sources; this lane does NOT take credit for their original large arithmetic descent, FE, Mellin, coefficient and interval methods.

## New mathematical result 1: exactly one central moment at explicit scale
- `GZKReduction.lean`: define `PublishedGZK2605 : Prop` as the **classical published Gross–Zagier–Kolyvagin theorem** analytic rank 1 ⇒ MW rank1 for this curve, but it is NOT provided as a Lean theorem and must NEVER be treated as an established kernel proof. With it, obtain `moment c 1=0`. Standard axioms only.
- `GZKThirdOnly.lean`: under explicit `PublishedGZK2605`, ∃c>0 with all even moments zero, first moment zero and E2605 BSD ↔ 3rd moment nonzero, CLEAN.
- `GZKExplicit2605.lean`: `E2605_explicit_third_only`, for the ACTUAL numerical C (no hidden existential c), proves E2605 BSD ↔ `FearlessSemiprimeRank3.moment FearlessExplicit2605.C 3 ≠ 0` under explicit PublishedGZK2605. CLEAN.
- `GZKPositiveHalf.lean`: `moment_three_eq_real_integral` converts complex Mellin moment to exact real ∫0∞log³(t)F(t)dt; `E2605_BSD_of_gzk_and_positive_half` uses GZK, integrability, positive ∫_{t>1}log³(t)F(t)dt. CLEAN.
- `PositiveHalfTwoInput.lean`: discharges integrability via other-agent `FearlessExplicitClose.moment_integrable 3`; endpoint `E2605_BSD_of_gzk_and_positive_half_two_inputs` takes ONLY two actual hypotheses: published GZK statement, positive t>1 third moment. CLEAN.

## New mathematical result 2: generic true Fourier interval method, kernel-certified
- `GridBounds.lean`: `lower_upper_per_term`, `finite_signed_heat_enclosure`, `signed_weighted_interval`, `log_cube_mono_on_interval`, `finite_heat_weighted_enclosure`. Complete Lean proof of signed exponential endpoint monotonicity and sign-correct log-cube weights. CLEAN.
- `GridIntegral.lean`: `lower_integral_cell` (cell integration of lower envelope) and `lower_cell_of_signed_fourier_tail` (finite signed coefficient prefix plus a genuine uniform tail bound => lower cell integral). CLEAN.
- `GridWholeCertificate.lean`: `E2605_of_finite_grid_certificate` combines finite cell lower bounds, integrability, and far tail to conclude E2605 weak BSD, given GZK, panel coefficient bounds and numerical margin. CLEAN but conditional.

## New mathematical result 3: eliminate arbitrary Fourier-tail hypothesis, connect to ACTUAL E2605
- `ActualEulerTail.lean`: `F_eq_generic_series` PROVES the actual elliptic heat function equals the generic finite-coefficient expansion used in the interval code. `finite_prefix_matches` proves finite subset indexing equivalence. `actual_E2605_Fourier_tail` proves that truncating the ACTUAL E2605 Fourier series at first K terms has a fully explicit exact quadratic-geometric tail. Uses earlier credited `FearlessSeriesBracket.series_tail` for the coefficient norm bound and analytic summability. CLEAN.
- `GeometricTailMono.lean`: `quadratic_geometric_tail_mono`, `q_antitone`, `E2605_tail_uniform_on_right`. The exact tail decreases with t, so the bound at LEFT ENDPOINT of any grid cell controls the entire cell. CLEAN, no arbitrary coefficient-tail assumption.
- `DirectFiniteCertificate.lean`: `E2605_BSD_of_actual_finite_grid` combines ALL the foregoing. Inputs: published GZK, monotone grid nodes beginning at 1, a real lower far-tail bound, and ONE STRICT FINITE PANEL SUM MARGIN (`R < Σ certifiedPanelLower K (nodes i) (nodes (i+1))`). Coefficients and local tails are the TRUE E2605 values and are no longer premises. This is a true FINITE certificate specification and a kernel-clean IMPLICATION. It does NOT prove the numerical panel margin or the far-tail inequality in Lean. Standard Lean axioms only.

## External number checks (NOT kernel claims)
- Independent rerun `Fearless2605Interval.py` results byte-for-byte equal to original: `M3(C)` in [1,130,630, 1,252,482]. Lower > 0.
- More independent fixed-point script `gpt6-close-20261201/E2605Moment3ExactInterval.py` at H=8, H=16 yielded strict positive bands; all computed enclosures overlap the primary.
- Other agent `GPT6_AUDIT_20261201_1320/PARI100kAudit.log` compares 100000 CM-twist coefficients with PARI/GP `ellan` independently, all exact matches. `Audited2605Scale.lean` independently kernel-proves rational scale enclosure `0.0004263803 < C < 0.0004263804`.
- These computations are persuasive and reproducible, but the huge rational panel arithmetic has NOT been translated into a kernel-certified Lean proof. No reason to claim E2605 fully kernel solved.

## Exact remaining tasks and decisive closes
1. FORMAL GZK: import or prove in Lean the published rank-one theorem (`PublishedGZK2605`). Its mathematical validity is not disputed; absence of its Lean formalization blocks a kernel claim.
2. NUMERIC -> KERNEL: instantiate `DirectFiniteCertificate.lean` at the coefficient cutoff K=100000 and explicit grid nodes, prove the rational cell sum margin and far-tail lower bound using `norm_num`, mathematically validated exp/log interval lemmas, and the independent binary-free integer certificate. This is finite but potentially expensive Lean data plumbing. The larger variant with 120k and 192 cells is also positive.
3. UNIVERSAL BSD: even an accepted formal E2605 proof remains ONE curve; unrestricted BSD requires higher-rank arithmetic-analytic equality for EVERY rational elliptic curve. Original target whole shot still ERROR at rapid decay, lower jet vanishing, leading nonzero.

## Reproduction
Run `/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312/REPLAY.sh` (in its original box; imports other-agent compiled modules and pinned FC project). `REPLAY.full.log`, SHA256SUMS + DEPENDENCIES_SHA256SUMS capture all receipts. Replay exit 0 means successful audit including EXPECTED whole-target failure, not BSD solved.
Compiler proof dependencies for each new CLEAN theorem printed: `[propext, Classical.choice, Quot.sound]`, no `sorryAx`.
No other agent sources modified, and no submission or points claimed.
