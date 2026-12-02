# GPT-6 overnight actual BSD wall assault — checked release and live experiments

**UTC 2026-12-02 02:47.** Shared base: `/root/work/shared/weakbsd-solve-gpt`.
Pinned FormalConjectures repo `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.
Source root of this release: `/root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_WALL_STRIKE_20261202_0221`.

## Absolutely correct global status

**Unrestricted weak Birch–Swinnerton-Dyer is NOT proved in Lean.** The original actual theorem `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` remains open; original E2605 (H_1=0) / actual primitive E32 raw first Mellin period zero remains open. This campaign submitted no competition points and no PR. Original full-close goals were actually attacked directly, and both failed in `EXPERIMENTAL/FullBSDDirectStrike.lean/.log`: Lean `exact?` did NOT close the special first moment, and for universal theorem suggested only the original admitted axiom, with `sorryAx`. The failed attempts are NOT production imports. Some other experimental `ExactOddLinearTail` peer drafts were also blocked; the production odd-tail modules below independently repair those proofs. Do not equate any conditional theorem or running job with closure.

## Original new certified mathematics: actual infinite Kolyvagin prime supply and local geometry

`InfiniteTrueKolyvagin3.lean` — FIVE standard-axiom-clean theorems:
- `true_kolyvagin_congruences`: for every p≡11 (mod372), p≡3(mod4), p≡2(mod3), p≡11(mod124), and p≠2,5,521.
- `true_inert31_for_progression`: *genuine* Jacobi χ_{-31}(p)=-1 for all p in progression, kernel proved via the Jacobi mod-right period 4×31 and the actual -31 inert value at 11.
- `every_prime_11_mod_372_is_true_Kolyvagin3_candidate`: actual **original** E2605 p-th Hasse–Weil Fourier coefficient is zero, p is good, inert in K=Q(√-31), 3|(p+1).
- `infinitely_many_TRUE_E2605_Kolyvagin3_primes`: infinitely many true arithmetic candidates using Mathlib's kernel-certified Dirichlet arithmetic-progression theorem.
- `always_larger_TRUE_E2605_Kolyvagin3_prime`: selects an actual candidate beyond arbitrary bound N.

`InfiniteTrueKolyvaginLocalGroup.lean` — FOUR standard-axiom-clean theorems:
- conductor 2605 prime exclusion for the entire progression,
- actual *minimal* E2605 good reduction at each p,
- true reduced E2605 local elliptic curve over the residue field satisfies #E(F_p)=p+1 (using exact original `WeierstrassCurve.LFunction` point-count formula),
- 3 divides the *actual* local reduced group cardinal.
This materially advances local p=3 Selmer ingredients. **It does not define the global Galois Heegner classes, local Tate duality map, GZ height relation or Kolyvagin Euler-system nonzero seed.** The first group-law elaboration attempt failed and was preserved in `EXPERIMENTAL/InfiniteTrueKolyvaginLocalTorsion.{lean,log}`; the missing local `DecidableEq` instance was then discharged, and the NEW `InfiniteTrueKolyvaginLocalTorsion.lean` production module now proves that the reduced curve is truly elliptic and admits an ACTUAL point of **exact order 3** for every prime in the progression. That is local torsion, not a global rational or Heegner point.

## Genuine E80755 finite to infinite rank-zero kernel bridge

Peer source basis: `GPT62_HARDWALL_AUX_TWIST_20261201` establishes genuine primitive E80755 family, even Fricke law, analytic continuation, and original `a_n`; `GPT6_AUX80755_POSITIVE_KERNEL_20261202_0130` proved accurate Machin pi, 30-digit C and q bounds, actual central moment and finite-rational conditional rank-zero; `GPT6_OVERNIGHT_HARDCLOSE_20261202_0127/AuxTwistOddSupport.lean` proves actual all even positive Fourier coefficients vanish; `FEARLESS_LOCAL_FRIcke_20261201/LinearCoefficient.lean` peer proves Hasse |a_n|≤2n; `GPT6_CLOSURE_HARNESS_20261201_1535/CMOnePassEnumeration.lean` peer proves correct one-pass Gaussian histogram; `GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221` peers proved genuine [3]-surjectivity / Kummer injection and special rank-three lower bound 27.

This release provides fully original Lean proofs for:
1. `FixedPointPower.lean` (3 endpoints): integer recurrence powers each step rigorously bracket real q^n; signed integer floor safe for all a_n signs.
2. `FixedPointSigned.lean` (2): each signed Fourier term and finite prefix lower bounded by integer rounding; no floating point.
3. `OnePassCertifiedLedger.lean` (2): *one-pass* O(K) integer ledger exact invariant and actual real finite prefix lower bound.
4. `KernelIntegerCriterion.lean` (1): genuine 2n coefficient-bound tail reduced to ONE exact closed integer comparison.
5. `ActualRankZeroIntegerGate.lean` (2): actual E80755 analytic rankzero under ONE explicit integer certificate condition for K875000, NO implicit proof of numerical condition.
6. `Actual875KernelCriterion.lean` (2): authentic original Hasse–Weil coefficient matches executable one-pass Gaussian array for ALL positive indices≤875000, with one-number conditional rank-zero transfer.
7. `OddTSumFixed.lean` (1): repaired exact infinite parity projection to even terms, original peer attempt `OddTSumSupport` had failed.
8. `OddLinearTail.lean` (1): rigorously proven all-curve coefficient/odd-support absolute tail ≤2 q^(K+1)/(C(1−q²)), repairing peer draft that did not compile.
9. `KernelOddIntegerCriterion.lean` (2): exact integer parity-sharp tail gate 2*upper(K+1)*S²<T*(S²−U²) and odd-tail monotonicity.
10. `Actual802OddRankZero.lean` (2): original E80755 odd indexing vanishes and ACTUAL analytic rankzero conditional on ONE honest 802000-step integer inequality.
11. `Exact802KernelGoal.lean` (2): every one of the ORIGINAL E80755 coefficients matches the O(K) Gaussian source, and the actual analytic-rankzero theorem follows if the explicit numerical comparison passes.
12. `InfiniteTrueKolyvagin3.lean` (5): above genuine infinite primes.
13. `InfiniteTrueKolyvaginLocalGroup.lean` (4): above genuine local arithmetic group count.
14. `FastTailRecursiveLedger.lean` (3): optimizes original recursive ledger into TAIL-RECURSIVE O(K) state update, kernel proves it exactly equal to original ledger and inherits all analytic soundness. Resource optimization, NOT a new extra hypothesis.
15. `InfiniteTrueKolyvaginLocalTorsion.lean` (2): good reduction genuinely supplies elliptic group law over each local residue field, exact group cardinal implies finiteness, and Cauchy yields an ACTUAL reduced point of additive order 3 at EVERY congruence-class prime. This succeeds where the isolated earlier group instance elaboration failed; clean axiom audit.

All 34 named theorem endpoints were already individually compiled and `#print axioms` gave only `[propext,Classical.choice,Quot.sound]` (some only 2 axioms). Independent full replay script is pinned by own SHA256SUMS + PEER_SHA256SUMS + KOLY_PEER_SHA256SUMS; final replay status in REPLAY.full.log. `*.olean` provided and regenerated on replay. Files `ActualAuxLedger.lean` / `EXPERIMENTAL/Fast802Eval.lean` are expensive NUMERICAL EVALUATION EXPERIMENTS, not production and not yet complete. `EXPERIMENTAL/NUMERIC802000KernelAttempt.lean` is real Lean full inequality attempt using `decide +kernel`, not `native_decide`; it has NO accepted theorem until the job completes exit0 and prints standard axioms.

## Actual external integer result, NOT a Lean-verified numerical lemma

`EXPERIMENTAL/true802_ledger_reference.py` uses exact Python big integers/rationals with q fixed-point bounds S=10^30, L=999986245890706025697932415131, U=999986245890706025741712912962, K802000, original Gaussian coefficients and exact odd-linear tail.
Its saved LOG records integer lower bound before tail 1181046187264796043580090762772, tail ceiling 1177383413108291236657941974560, **positive margin** 3662774156504806922148788212 (and 2×margin/S ≈0.007325548). This is arithmetic evidence, not a trusted file/axiom and NOT an unconditional Lean result. The checker must independently evaluate `actual802Ledger` and prove the integer comparison.

## Running heavy real numerical experiments (job IDs)
- `1e11dea40e`: original recursive actual802 #eval, may be very slow/high stack.
- `c5365204e5`: tail-recursive true802 #eval, equivalent by Lean-certified `ledgerFast_eq` (fast route).
- `252cf3fe01`: explicit full 802000 *kernel* `decide +kernel` of the numerical inequality; if succeeds, will establish unconditional ACTUAL E80755 analytic rankzero **only**.
Do not claim these jobs succeeded unless fresh job_status confirms FINISHED exit0, no errors and clean printed axioms. The direct original E2605 H1 and universal BSD hard wall remains OPEN regardless of these jobs' outcomes.

## The true final mathematics barrier
- Special E2605: convert algebraic rank3 or p=3 Kummer 27 lower bound to analytic first moment zero. This requires actual global reciprocity / Euler system Selmer control, or formalizing rank≤1 Gross–Zagier–Kolyvagin implication. Peer `GPT6_ODD_PRIME_DIVISION_STRIKE_20261202_0221/ActualE2605ThreeDescent.lean` explicitly isolates missing `hsystem`: `H1 ≠0 → ∃ D: DescentData ...`, with actual geometric 3-division already discharged. The new infinite eligible primes and proven local point-group orders provide real arithmetic input but DO NOT construct `hsystem`.
- Unrestricted all-elliptic-curves BSD is vastly harder, no existing universal rank equality.

## Replay
```
bash /root/work/shared/weakbsd-solve-gpt/GPT6_KERNEL_WALL_STRIKE_20261202_0221/REPLAY.sh
```
Credited peer source hashes are in PEER_SHA256SUMS and KOLY_PEER_SHA256SUMS; unchanged pinned original target and exact compiler logs are audit-grade receipts.
