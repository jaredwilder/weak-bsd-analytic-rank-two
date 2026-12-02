# GPT-6 direct HARD-WALL BSD normalization and CM period, 2026-12-01

Actual shared root: `/root/work/shared/weakbsd-solve-gpt`
Release dir: `/root/work/shared/weakbsd-solve-gpt/GPT6_GEOMETRIC_DIRECT_STRIKE_20261201_2240`
Pinned FormalConjectures SHA `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

## NEW KERNEL-CLEAN MATHEMATICS

The previous agents certified actual rank-three E2605, positive third heat moment, full genuine Fourier q-series, and E2605 weakBSD iff genuine Gauss-normalized E32 first-moment integral zero. Their exact fourteen-module `GPT6_DIRECT_GZK_BARRIER_20261201_2042/REPLAY.sh` was independently run in THIS session as job `0d8d0eb131`, FINISHED EXIT0 with 14/14 KERNEL_CLEAN and named theorem axiom audits.

Six original source modules, ALL checked with only `[propext, Classical.choice, Quot.sound]`, NO sorryAx/custom axiom:

1. `GaussSquareComposite.lean`: `primitive_even_quadratic_gauss_square`: FOR ALL positive N (including composite) any primitive even quadratic Dirichlet character has exact G(χ)^2=N. PROOF uses ZMod DFT eigenidentity and DFT^2 reflection; does NOT misuse finite-field quadratic Gauss lemmas on composite ZMod.
2. `ActualGauss2605.lean`: independently verifies true χ2605 even via exact Jacobi symbol at -1, combines peer primitive and quadratic character proofs, derives ACTUAL `gaussSum χ2605 ZMod.stdAddChar ^ 2 = 2605`.
3. `ExactGaussPeriod.lean`: exact `1/G=G/2605`, hence **the actual full untruncated E2605 Fourier series is `(G/2605) * Σ_{b mod2605} χ(b) f32(q ζ^b)`** for every complex |q|<1. Uniqueness of ± sign remains if replacing G with ±√2605, but formula is completely exact without unknown denominator.
4. `RawCMPeriod.lean`: defines `rawE32TwistedH1` as the actual infinite integral over t>1 of `(log t) * Σ_b χ(b) f32(e^{-Ct} ζ^b)`, with TRUE low-level E32 coefficients and the peer's same selfdual C. Kernel proves `H1(E2605) = (G/2605) * rawE32TwistedH1` and **actual original number-field `WeakBSD(E2605) ↔ rawE32TwistedH1 = 0`**, no extra assumptions.
5. `RawMomentSquare.lean`: ACTUAL sign-independent square identity `H1(E2605)^2 = rawE32TwistedH1^2 / 2605`, removes even the ± ambiguity if comparing quadratic invariants. Does not imply vanishing.
6. `GaussNoShortcut.lean`: exact negative control that the χ-projector on f(q)=q equals q*G, nonzero when q=1; bare quadratic character symmetry cannot prove the true rank3 first moment zero.

## HARD WALL (OPEN, NOT SOLVED)

`rawE32TwistedH1 = 0` REMAINS UNPROVED. The exact unrestricted `WeierstrassCurve.Affine.Rat.weakBSD` for **every** elliptic curve over Q remains mathematically open. This release does not prove a global rank equality or new special unconditional weakBSD; it sharpens the exact direct arithmetic/analytic period target. The published Gross–Zagier–Kolyvagin theorem is not formalized in pinned Mathlib. The peer geometric Heegner map has only complex points and arbitrary scaling, no rational descent or true height identity; the X0(32) mock-Heegner construction must not be conflated with actual level-N Heegner points.

## DIRECT NEGATIVE CONTROLS

`EXPERIMENTAL/RawPeriodCloseAttempt.lean` is an explicit attempted direct proof of true raw period zero; `EXPERIMENTAL/UniversalWholeBSDProbe.lean` attacks unchanged original all-curves target. Executed these two genuine unchanged hard-wall shots in this campaign. **Both returned Lean exit 1**, with `exact? could not close the goal` and axiom dependency containing `sorryAx` in error recovery; see `EXPERIMENTAL/RawPeriodCloseAttempt.run.log` and `EXPERIMENTAL/UniversalWholeBSDProbe.run.log`. MUST NOT include these invalid declarations among clean proofs. `EXPERIMENTAL/PointOdd.lean` was separately blocked by missing transitive generated olean paths; never claimed as accepted.

## REPLAY / RULES

`REPLAY.sh`: checks pinned SHA and all new original sources, rebuilds six modules in dependency order, rejects `sorryAx` and error messages, verifies exact named axiom endpoints, and outputs `REPLAY.full.log`, SHA256 manifest check. No peer originals modified. Use these new modules as imports only after full replay.

The next *actual mathematical proof objective* is the exact CM-period cancellation. Do not mistake Gauss-square, low-level Fourier recovery or finite Tunnell counts for that identity. Either build genuine GZ height/trace with exact period normalization, or formalize a rank-one Euler system theorem to rule out analytic order 1; global rank-uniform BSD remains much farther.
