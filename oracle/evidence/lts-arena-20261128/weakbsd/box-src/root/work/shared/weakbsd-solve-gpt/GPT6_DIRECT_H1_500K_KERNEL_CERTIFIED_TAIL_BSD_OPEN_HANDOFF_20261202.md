# Dec 2 2026 -- direct E2605 H1 kernel marathon, infinite tail closed, full BSD OPEN

## Exact original target

The user requires `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` without `sorryAx`. We tested it; no proof. Also tested actual `WeierstrassCurve.Affine.NumberField.WeakBSD (FearlessSquarefreeAnalytic.W 2605).toAffine` and literal `FearlessExplicitClose.H 1=0`. Both FAIL. This release does not claim even special E2605 BSD kernel completion, much less universal BSD.

## New mathematically material **unconditional** kernel results, directly about TRUE E2605 H1

Pinned Lean4 4.33.1 FormalConjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, native E2605 `y²=x³−2605²x`, actual L-series, no replacement Fourier sequence.

Six original new Lean modules, each source-compiled and axiom-audited with only `[propext,Classical.choice,Quot.sound]`:

1. `H1TailGammaProbe.lean`: rigorous exact Laplace/Gamma identity `∫_0∞ t exp(−bt)dt=1/b²` for b>0.
2. `H1TrueOneTermTailBound.lean`: **exact actual logarithmic Mellin coefficient** integral bound `∫_1∞ log(t) exp(−at)dt ≤100 exp(−0.9a)/a²`, all a>0, no numeric oracle.
3. `ActualE2605H1ExactFourierTail.lean`: true elliptic E2605 coefficient bound `|a_n|≤n²` yields uniform fully infinite integrated tail `|∑_{n>K} a_n∫log(t)e^{−Cnt}dt|≤100*q^(K+1)/(C²(1−q))`, `C=FearlessExplicit2605.C=2π/√217152800`, `q=exp(−0.9C)`.
4. `ActualE2605H1FullSeriesIdentity.lean`: **unconditional exact central H1 identity**, including proved integrability, interchange of infinite Fourier sum and integration, true native curve LFunction coefficients: `FearlessExplicitClose.H 1 = ∑_{n≥1} a_n ∫_1∞log(t)e^(−Cnt)dt`.
5. `ActualE2605H1CertifiedTruncation.lean`: FULL original H1 error bound after any first K true coefficient integrals (not a surrogate).
6. `ActualE2605H1FiniteTail500k.lean`: NEW exact kernel theorem
  `|FearlessExplicitClose.H 1 - certifiedPartialFirstMoment 500000| < 1 / 10^68`.
  Uses native `FearlessMomentGrid.scale_interval` for `C`, true `FearlessTailNumeric.exp_neg_one_upper`, and rational inequality checked by Lean. No floating approximations, no GZK assumption, no `sorryAx`.

**Important distinction:** the finite sum `certifiedPartialFirstMoment 500000` is DEFINED exactly but is NOT numerically or symbolically evaluated in Lean. Therefore the theorem is NOT `|H1|<10^-68`, and certainly NOT H1=0.

## Independent external numeric experiment, NOT a kernel certificate

GP `H1NumericalDirectLarge.gp` with PARI's true `ellan(E,n)` coefficients and `eint1(C,n)` exponential integral evaluates the finite 500000 term sum to `−7.7022475095...×10^-95` at 115-digit working precision. PARI integral truncation is diagnostic floating arithmetic only and uses no certified interval enclosure. Per-term E1 formula obtained by integration by parts; cannot substitute those floats for a Lean interval theorem. The `H1NumericalDirectLarge.log` retains n=100k,200k,300k,400k,500k progression. Note GP's standalone original formula with 500k is correctly weighted; original approximate exponential truncation bound in GP is conservative but UNVERIFIED by Lean. The clean new Lean theorem uses a different, fully proved `0.9*C` exponential bound.

## All full-goal attacks and exact hard mathematical failure

- `negative/ActualE2605HeightGapFullClose.lean` attempted the real quantitative NT-height route using peer true native K31 height positivity. Kernel shows missing **normalized actual rational Heegner point P and true Gross–Zagier equality `H1=c*height(P)`**, plus inequality `H1≤c/10^46`. No such actual GZK identity follows from positive-definite height alone.
- `negative/H1Refire.lean` attacks literal `FearlessExplicitClose.H 1=0` after new bound. Lean fails: `|H1 − S500000|<10^-68` together with actual rank3/positive H3 does NOT imply H1=0 without finite-sum certified value AND a proven nonzero separation theorem.
- `negative/E2605WeakBSDRefire.lean` targets true original special native weakBSD and fails at H1=0.
- `negative/UniversalBSDRefire.lean` targets unchanged `type_of% @WeierstrassCurve.Affine.Rat.weakBSD`. The compiler exits0 only because `exact?` selects the UPSTREAM admitted original. `#print axioms` exposes `sorryAx` => **REJECTED**.
- `UniversalRankFullDirectAudit.lean`: an attempted upstream universal-source import failed because its `.olean` was not present; never counted as mathematical progress.

**Only actual remaining paths:** (A) formalize the published low-analytic-rank Gross–Zagier–Kolyvagin theorem for the true E2605 curve, giving rank1 under nonzero H1 and contradiction with kernel-proved rank3; or (B) genuinely prove the exact low-level E32 log-weighted period zero. The quantitative height-gap variant additionally needs actual normalized Heegner rational point/height derivative identity and a certified bound on the finite sum. Neither path is closed. Even special E2605 formal completion does NOT prove all-curves universal BSD.

Peer credits: `FearlessExplicit2605`, `FearlessExplicitClose`, `FearlessMomentGrid`, `FearlessTailNumeric`; 5000-true-coefficient positive H3 release `GPT6_HARDCLOSE_20261201_1655`; true native NT height from `FULL_BSD_NERON_TATE_GZ_NORMALIZED_20261202_1948`; actual Heegner CM trace from `FEARLESS_GEOMETRIC_STRIKE_20261201`; Claude's direct E34 modular-symbol campaign and criticism. This release adds *only* material directly controlling the original H1 and tests original final roots, no contest points or PRs.

## FINAL REPLAY STATUS — 2026-12-02 after 21:01 UTC

Remote GPT-BOX independent job `f7afcb1502` returned exit code **0**, denoting successful audit/replay, NOT a BSD proof. `REPLAY.full.log` terminates `SIX_E2605_H1_ANALYTIC_MODULES_CLEAN_AND_DIRECT_500K_ERROR_LT_1e-68__FULL_BSD_STILL_OPEN`. Exactly SIX new source modules independently compiled with SIX standard-axiom endpoint audits and zero accepted `sorryAx`; original H1, E2605 weakBSD, and universal all-curves BSD all explicitly rejected by root axiom/goal audits. Ten own source SHA256 pins (6 positive, 4 negative), seven direct peer source SHA256 pins all verified. Not a clean full-transitive rebuild of every historical dependency. The PARI numerical 500k partial sum is NOT a certified finite-sum Lean enclosure. There was no PR/points submission.
