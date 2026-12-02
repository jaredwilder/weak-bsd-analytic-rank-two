# GPT-6 kernel strike — real BSD proof campaign — 2026-12-01

## Scope and proof verdict

**Full target remains OPEN.** `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` demands equality of algebraic and analytic ranks for *all* nonsingular rational elliptic curves, and is not proved by these modules. No PR or LeftToSolve solved-points claim was made. Do not silently use the historical `sorry` in FormalConjectures as an assumption.

This isolated release implements **14 Lean theorem modules + one aggregate `KernelRelease.lean`**, builds them without `sorryAx`, and proves several real analytic/numeric-certificate mechanisms previously missing from the shared E2605 work. Source files are in this directory; original sibling-agent files were not edited.

## Existing sibling work audited and imported

1. Claude `close2937.lean` has unconditional clean `Close2937.E29_weakBSD`, `.E37_weakBSD` plus exact Mordell-Weil ranks for those curves; sibling `close5361` has E53/E61, each for a *specific rank-one curve*. Do not extrapolate to universal BSD.
2. Shared `FearlessClose2605Upper.rank_three` proves MW rank **exactly 3** for `E2605: y²=x³−2605² x`, via exhaustive 2-descent; `FearlessExplicit2605` identifies actual Fourier coefficients and odd self-dual FE of the true elliptic L-series at `C=2π/√(32*2605²)`. `FearlessSquarefreeMoments` and `FearlessOddMomentHalf` give the central Mellin moment criterion.
3. Independent PARI/GP from prior GPT-6 audit matched **all 100,000** coefficient integers, SHA-256 `bacd610634ceeeb71af67c25f58fa05f6326439f8989535e71adc8aa184da2c9`. The exact rational Python integral certificate gave half-third-moment enclosure `[565315, 626241]` and full `[1130630,1252482]`; **not** Lean-certified as an integral inequality yet.
4. Independent old audit `GPT6_AUDIT_20261201_1320/Audited2605Scale.lean`: kernel-proves `4263803/10^10 < C < 4263804/10^10`. This is directly imported here.
5. Sibling `GPT6_CLOSE_20261201_1312/GridWholeCertificate.lean`, `ActualEulerTail.lean` supply actual-series-to-grid integral mechanics; `FearlessTail3` supplies the exact remote integral bound; `FearlessGridWitness.lean` supplies 617 explicit integer cell records organized in 31 blocks. All mentioned source lemmas on the successful paths have standard axiom audits.
6. New sibling `gpt6-close-20261201/E2605Moment3Close.lean` gives a conditional exact 3rd-moment equivalence at the self-dual scale. This work independently complements the explicit `FearlessExplicit2605` half-integral route here.

## New Lean deliverables — all compiled exit 0 / only standard axioms

### Infinite analytic obligations **removed for E2605**

- **`TailMonotone.lean`**: `GPT6Strike.tail_mono`: monotonicity of the exact `n²` geometric-series tail for `0≤r≤s<1`.
- **`UniformE2605Tail.lean`**: `GPT6Strike.E2605_uniform_100000_tail`: actual E2605 heat Fourier function approximated by true coefficient prefix through 100000 with **absolute error strictly <1/10000 for every real t≥1**, kernel-checked using the exact natural-number inequality `2*2350^1700<2351^1700` and `exp x ≥1+x`. No black-box floating calculations.
- **`KernelStrikeGrid.lean`**: `GPT6Strike.E2605_grid_without_fourier_tail`, plugs this theorem into sibling `GridWholeCertificate` to **discharge the universal-in-grid truncation-tail hypothesis**.
- **`E2605FarTail.lean`**: `GPT6Strike.E2605_far_integral_abs_lt_one`: rigorously `|∫_T^∞ (log t)^3 F(t) dt|<1` for **T≥200000**, using sibling `FearlessTail3.tail_bound` and the checked integer inequality `1152*2350^4*564^192<689^192`. Also provides `E2605_far_integral_ge_neg_one`.
- **`E2605FiniteReduction.lean`**: `GPT6Strike.E2605_BSD_of_finite_cells_only`, a **kernel-clean conditional endpoint**: weak BSD for E2605 follows from explicit GZK hypothesis, finitely many exact *real* panel-lower checks, monotonically increasing grid reaching 200000, and a finite positive sum. There are NO remaining Fourier tail or far-integral hypotheses.

### Exact 617-record integer witness promoted to real arithmetic

- **`CellRealSound.lean`**: `GPT6Strike.valid_cell_real_lower` proves that *any* integer `FearlessGridWitness.Cell` satisfying the Lean-verifiable `valid` formula gives the appropriately rescaled real signed panel inequality. Sign-dependent branch is handled by exact integer-real casting; no `native_decide` or `sorry`.
- **`RowsCore.lean`**: `E2605_witness_real_sum_gt_500000` proves the **entire** integer witness total, converted into real units, exceeds 500000; `E2605_witness_real_dominance` transfers a pointwise lower envelope into a strict positive list sum.
- **`RowsCertificate.lean`**: `E2605_witness_all_rows_valid` stitches all **31** separately kernel-checked cell blocks into `∀v∈rows,valid v`; `E2605_witness_all_real_lower` applies the actual fixed-point real casting to each of **617** rows, and `E2605_witness_real_panels_sum_gt_one` proves the sum of those *algebraic, recorded* real panel expressions is greater than 1. This is a true integral *candidate* witness; to infer an integral bound one MUST still prove each recorded `p,n,l,u` bounds the actual finite Fourier and real-log endpoint values. Do not confuse `Cell.valid` with `exp/log` validation.

### Mathematical soundness of the remaining exp/log finite checks

- **`ExpCertificateCore.lean`**: `GPT6Strike.expTaylor34_abs_error`: degree-33 Taylor polynomial approximates **true real exp** within absolute error **<1e-37** for all real `|x|≤1`, from Mathlib's rigorous `Real.exp_bound`; `exp_neg_interval_from_squaring` proves repeated squaring of rational interval brackets; `exp_neg_from_taylor_certificate` converts *finite rational polynomial* comparisons into true `exp(-x)` intervals. All kernel checked.
- **`LogCertificateCore.lean`**: `GPT6Strike.log_24term_interval`: for all `1≤t≤2`, the true real log is between the arctanh-polynomial `2*sum_{i<24} z^{2i+1}/(2i+1)` and that polynomial plus `2*z^49/(1-z²)`, where `z=(t−1)/(t+1)∈[0,1/3]`. Mathematical soundness supplied by Mathlib's log series lemmas.
- **`E2605EndpointCertificate.lean`**: `E2605_exp_from_rational_taylor_node`: at **any t≥0**, checks two rational 34-term Taylor intervals at the existing kernel-certified `C_lower`, `C_upper`, then uses certified squaring to bound the actual Fourier exponent `exp(-C*t)`! No numerical approximation postulated.
- **`LogDyadicCertificate.lean`**: `log_dyadic_24term_interval`: extends the log polynomial interval to **all dyadic bands `2^k≤t≤2^(k+1)`**, with an exact `k log 2 + log(t/2^k)` argument and error; the entire [1,200000] integration range is covered by explicit rational certificates.
- **`LogSharpTail.lean`**: NEW theorem `arctanh_upper_remainder_sharp` proves the exact sharper geometric logarithm tail including denominator **`2n+1`** by comparing the positive infinite arctanh series to a geometric series. At n=24 this is the missing factor 49; `#print axioms` is clean.
- **`LogSharpCertificate.lean`**: NEW `log_24term_interval_sharp` for `[1,2]` and `log_dyadic_24term_interval_sharp` for every dyadic band, using precisely `2*z^49/(49*(1−z²))`, matching the original witness generator. Clean kernel, no added hypotheses.

### Aggregate replay

`KernelRelease.lean` imports every production branch, performs nine transitive `#print axioms` audits, exit 0; `KernelRelease.log` contains exactly the standard `[propext, Classical.choice, Quot.sound]` entries, no `sorryAx`.

## Honest residual gates: no sleight of hand

**A. Concrete per-node rational checks.** Generate Lean-readable rational Taylor comparison receipts for exponential q at the 618 relevant nodes, using `E2605_exp_from_rational_taylor_node` and exact coefficient values. Prove signed finite `pos` and `neg` polynomial bounds using `Finset.sum_le_sum` and monotonic polynomial evaluation (existing `FearlessSeriesBracket`, `GridBounds`). Code generation can be in Python, but each proposition must be checked by the Lean kernel.

**B. Concrete log enclosure receipts.** Use `log_dyadic_24term_interval_sharp` at each rational node to validate each recorded `l,u` in `FearlessGridWitness`. **UPDATE: the missing factor-of-49 log remainder was proved in this campaign.** `LogSharpTail.arctanh_upper_remainder_sharp`, `LogSharpCertificate.log_24term_interval_sharp`, and `LogSharpCertificate.log_dyadic_24term_interval_sharp` are all kernel-clean and establish `2*z^49/(49*(1−z²))`, exactly matching the analytical formula in the Python witness generator. Concrete per-node rational polynomial inequality receipts are still required; however, there is no longer a log-remainder mismatch and no need to loosen/rebuild the existing `u` values solely for this reason.

**C. Wire 617 records to a global interval partition.** `FearlessGridWitness.contiguous` proves the stored adjacent endpoints match and `endpoints` proves the grid starts at 1 and exceeds 200000. Convert those list facts into the `nodes`, `lower`, and per-cell conditions of `E2605_BSD_of_finite_cells_only` (or use sibling `FearlessGridClose.positive_third_of_grid`). Existing `RowsCertificate` certifies all integer and rescaled real arithmetic but not this interval-partition interface. Once A/B/C close, a **strictly positive true integral** is proved kernel-wise.

**D. Formalize/certify the explicit Gross–Zagier–Kolyvagin input**: `PublishedGZK2605` (or `LowAnalyticOrderRigidity2605`) is an explicit hypothesis, not a Lean theorem and not an axiom. Source literature proves analytic rank one => algebraic rank one, but Mathlib lacks the required theorem. Even after A–D this certifies only E2605.

**E. Unrestricted BSD**: separately prove for EVERY E/Q that analytic rank equals MW rank; the universal statement is still a major open problem. Shared `FearlessUniversalCuspHeat.global_rapid_of_modularity` gives important analytic-continuation components, but order-versus-rank remains the decisive global obstruction. Any purported universal proof with `sorryAx`, hidden assumptions, alternate statements, or `False.elim` from inconsistency is invalid.

## Execution and integrity

`REPLAY.sh` runs the full 15-module set in dependency order from the pinned Lean project with the current shared library paths. No original agent files/branches overwritten. `SHA256SUMS` records immutable source hashes and successful log receipts. Use `sha256sum -c SHA256SUMS` to verify.

There was no external PR/contest submission or claimed points in this campaign. This is a real production handoff, not a victory claim for full BSD.

## Final release verification

A complete fresh replay of the original 13-module release returned exit 0 with each of 13 files passing. Two new sharp-log modules (`LogSharpTail`, `LogSharpCertificate`) then compiled separately with exit 0, and the updated 15-module aggregate `KernelRelease.lean` rebuilt with exit 0. Its nine transitive axiom audits are `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`. The updated `REPLAY.sh` includes all 15 modules in dependency order.
