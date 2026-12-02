# GPT-6 independent BSD audit / incremental Lean release — 2026-12-01 UTC

## Scope and status

Target: `WeierstrassCurve.Affine.Rat.weakBSD` (universal rank equality): **OPEN**, no proof or contest submission claimed.

Focused curve: `E2605 : y^2 = x^3 - 2605^2 x` (conductor 217152800, root number -1 per PARI/GP). Shared source `FearlessClose2605Upper.rank_three` has standard Lean axiom audit establishing exact Mordell-Weil rank 3; `FearlessExplicit2605` establishes genuine L-series agreement and odd functional equation.

## New artifacts in this directory

1. `PARI100kAudit.py` / `PARI100kAudit.log`: independently constructs first 100,000 CM lattice + Jacobi twist coefficients, compares every term against PARI/GP `ellan(E,100000)`. **100000/100000 exact integer matches, exit 0**. SHA-256 of JSON-compressed coefficient array: `bacd610634ceeeb71af67c25f58fa05f6326439f8989535e71adc8aa184da2c9` — exactly matches the rational interval certificate. This does not substitute for the Lean L-series identity; that is separately checked by existing `FearlessSquarefreeCoeff`/`FearlessExplicit2605`.
2. `independent_replay.log` + `replay_sha256sums.txt`: original `Fearless2605Interval.py` rerun cleanly, exact Fraction/fixed-point decisions; full third heat moment integer enclosure `[1130630,1252482]`, half-integral `[565315,626241]`, 618 nodes, cutoff n=100,000. Uniform coefficient tail < ~7.465e-6 for t>=1; tail-integral < ~2.419e-15. **This is rational-arithmetic computation, not a Lean theorem about a real integral**.
3. `IntervalCoarsePi.py` / `.log`: independent parameter sensitivity replay using broader `3.141592 < pi < 3.141593` and scale lower 0.0004263802 instead of 0.0004263803. Reproduces **the same integer enclosures**, exit 0. May be useful for quick formal pi lemmas, but the original fine interval was formally proved in #4.
4. `Audited2605Scale.lean` / `.log` / `.olean`: a NEW **kernel-clean, strict real rational scale enclosure** `0.0004263803 < FearlessExplicit2605.C < 0.0004263804`. Proved from mathlib's rigorous `Real.pi_gt_d20`, `Real.pi_lt_d20`, a rational enclosure of `sqrt 217152800`, and `nlinarith`. Lean exit 0, axioms `[propext, Classical.choice, Quot.sound]`. Can be imported by adding this directory to `LEAN_PATH`.
5. `AuditedBSD2605Bridge.lean` / `.log` / `.olean`: NEW clean bridge, removes an unnecessary `IntegrableOn` hypothesis by reusing `FearlessExplicitClose.moment_integrable`. Under explicit `PublishedGZK2605` assumption and **only** the strict real half-moment positivity input `0 < integral_{t>1} log(t)^3 F(t) dt`, proves weak BSD for the specific E2605; Lean exit 0 and standard foundational axiom audit. Does NOT prove the two hypotheses or the universal theorem.
6. `independent_coeff_check.py`: shorter independent 1000-coefficient comparison (superseded by full 100k).

Independent PARI/GP test: `ellanalyticrank(E,100)` -> `[3,508.01977092992417904896191759406534171]`, **numerical, not a proof**. `ellrootno(E)` -> `-1`, `ellglobalred(E)` conductor `217152800`.

## Immediate exact obligations

A. **Numerical certificate -> Lean theorem**: prove `0 < ∫ t∈Ioi (1:ℝ), (Real.log t)^3 * FearlessExplicit2605.F t`. Shared `FearlessMomentGrid.lean` and `GPT6_CLOSE_20261201_1312/GridBounds.lean`, `GridIntegral.lean` now establish portions of a general bound-to-integral framework. Need finite 100k coefficient verification in kernel (or a shorter kernel-checkable certificate), elementary exp/log enclosures and infinite series/tail bounds. `Audited2605Scale.E2605_explicit_scale_bounds` eliminates one of these obligations.
B. **GZK formalization**: classical analytic-rank-one => algebraic-rank-one theorem for E/Q is known in the literature but represented in Lean as the explicit premise `PublishedGZK2605`; do not mislabel it as proven. Could import a certified formalization if made available.
C. **Universal target remains open** even after completing E2605: every E/Q must have analytic continuation and equality of analytic and algebraic ranks, not merely this rank-three example.

## Lean replay

From `/root/arena/slots/fable-bsd/.oma/formal-conjectures`, run `lake env bash -c 'export LEAN_PATH="$LEAN_PATH:/root/arena/solve/e13kern/olean:/root/work/shared/weakbsd-solve-gpt/fearless-jet-build:/root/work/shared/weakbsd-solve-gpt/fearless-campaign-build:/root/work/shared/weakbsd-solve-gpt/fearless-replay-build:/root/work/shared/weakbsd-solve-gpt:/root/work/shared/weakbsd-solve-gpt/GPT6_CLOSE_20261201_1312:/root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320"; lean --root=/root/work/shared/weakbsd-solve-gpt /root/work/shared/weakbsd-solve-gpt/GPT6_AUDIT_20261201_1320/Audited2605Scale.lean'` and similarly `AuditedBSD2605Bridge.lean`.

No existing agent files, roots, or branches modified. No axiom/sorry/native_decide in new Lean endpoints. New source integrity via `SHA256SUMS` below.

## Sparse executable coefficient witness

`E2605_coefficients_100k_nonzero.csv` is the exact PARI `ellan` nonzero subset through n=100000, sorted as `n,an`; `sparse_coefficients.py` regenerates it from the independent Hecke implementation. Use this sparse list, rather than evaluating all 100000 coefficient terms at every grid checkpoint, to reduce a potential Lean arithmetic certificate. SHA-256 checks are appended to `SHA256SUMS`.
