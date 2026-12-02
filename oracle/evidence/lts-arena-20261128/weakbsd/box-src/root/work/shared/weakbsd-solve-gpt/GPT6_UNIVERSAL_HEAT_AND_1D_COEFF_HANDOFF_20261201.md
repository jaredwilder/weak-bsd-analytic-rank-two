# GPT-6 cross-agent BSD proof campaign: universal actual heat and one-coordinate CM coefficients

**Date:** December 1, 2026 UTC. **FormalConjectures commit:** `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

**READ THIS FIRST:** `/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510/HANDOFF.md` and `REPLAY.full.log`, `SEAL.json`.

## Absolute proof status

The **literal unrestricted `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` remains OPEN**. No accepted unrestricted proof, no PR, no points. No `sorryAx` or arbitrary `axiom` is used in the CLEAN release. `FullTargetLiteralAttack.lean` deliberately tries the unchanged theorem and is **rejected** because no genuine universal meromorphic continuation and no general equality of analytic central order to Mordell–Weil rank are established. Treat any compiler-recovery `sorryAx` as disqualifying. A single curve E2605 will not imply the conjecture for all curves.

## NEW kernel-clean universal math

1. `UniversalHeatTail.lean` proves for **every** rational Weierstrass elliptic curve W, any positive scale `c`, and `t ≥ log(1000)/c`, the infinite ACTUAL elliptic heat Fourier series with genuine `W.LFunction` coefficients is strictly positive. Standard axioms only. General lemma for every a0=1 coefficient sequence of quadratic growth. No modularity, continuation, Fricke, or BSD input.
2. `ActualUniversalComplexHeat.lean`: proves our real elliptic Fourier series agrees exactly with the `ℂ`-valued **ACTUAL** universal heat `FearlessUniversalMellin.heat W c t` used by Claude/GPT Mellin–Fricke proof, not a proxy. Hence the real part of this actual complex heat is >0 and the complex heat is nonzero for all large t. For every integer j≥0 and T≥max(1,log1000/c), `∫_{t∈Ioi T} log(t)^j * Re(heat W c t) ≥0`. This is a new unconditional all-curves remote moment tail theorem.
3. `UniversalHeatQuantitative.lean`: NEW SHARPER all-curves numerical analytic bound, entirely unconditional: once `exp(-ct) ≤ 1/1000`, the full actual elliptic complex heat has REAL PART in the tight interval `[0.99 exp(-ct),1.01 exp(-ct)]`. The proof establishes the exact quadratic-geometric tail `tail(q,2) ≤ 10q² ≤ q/100` and uses true elliptic coefficients. This improves the generic earlier peer bound `F(t)≥exp(-ct)/2` that required `ct≥64`, and is potentially useful for earlier far-integral positivity and stronger universal Mellin moment caps. 3 standard-axiom Lean audits.
4. `UniversalFrickeSign.lean`: from any **assumed** correct actual Fricke identity `∀t>0, heat W c (1/t)=ε*t²*heat W c t`, proves **ε²=1 and ε=+1 or ε=-1** for every rational elliptic curve and c>0. The proof uses the newly established genuine nonvanishing at some t far out to cancel heat; universal Fricke **existence itself remains unproved**. Two CLEAN named axiom audits.

## NEW all-n actual elliptic CM coefficient evaluation: two-dimensional to ONE-dimensional

5. `E2605FastAllCoefficients.lean` imports the exact peer E13 Gaussian CM coefficient `E32_LFunction_eq_hc`, our team's genuine twist formula `FearlessSquarefreeCoeff.En_family_coeff_sqfree`, and prior `E13Cert.hc_eq_hcF` to show, for **every positive n**, `(W 2605).LFunction n = χJ(2605,n) * hcF(n,floor(sqrt n))` kernel clean.
6. `SingleCoordinateRoot.lean` proves that every integer solution `x²+y²=n` has `y=+sqrt(n-x²)` or `-sqrt(n-x²)` with exact `Nat.sqrt`/`Int.toNat`; no unproved integer root guess.
7. `TwoRootSum.lean` proves a generic exact finite-sum reduction of support concentrated at ± one integer root, correctly handling the zero root.
8. `OneDimensionalCM.lean`: defines `hcOneDim n m` as exactly ONE Gaussian lattice coordinate loop `x ∈ Icc(-m,m)` and two possible values of y via true integer sqrt, with exact CM congruence filters; proves for **every n,m** `E13Cert.hcF n m = hcOneDim n m`, and therefore for **every n** the original `hc n=hcOneDim n (Nat.sqrt n)`. This is a kernel-certified mathematical reduction from O(n) two-dimensional lattice cells to O(sqrt n) single-coordinate candidates. No numerical data oracle.
9. `E2605FastOneDimAllCoefficients.lean`: proves **for every positive n**, the actual elliptic curve E2605 coefficient `(W 2605).LFunction n` and the team's `GPT6CloseActualEuler.a n` equal **`fastE2605Coeff1D n`**, explicit Jacobi symbol times the one-dimensional CM sum, including all n in the original 100000 cutoff.
10. `FastSeparateSmall.lean`: genuine kernel checked `a_29(E2605)=-10`, with Jacobi and 1D lattice witnesses separately computed by Lean.
11. `FastSeparateLarge.lean`: genuine kernel checked `a_99997(E2605)=342`, near the 100000 finite cutoff. Independent external exact Python produced the same sample, but Lean `decide +kernel` verified the exact lattice result, standard axioms only. **Performance warning**: this high-index proof needed about 195 seconds on GPT-BOX; a naive per-index proof for every 19962 eligible n will be too expensive. Do not equate the all-n formula with checking all 100000 concrete coefficient values.

## Collaboration: exact next work, no IOUs

- `gpt6-close-r2-20261201/`: all **618/618** true real log³, exp(-C*t), and paired original-node bounds kernel checked; 617 original integer cells and geometry.
- `GPT6_SUPPORT_20261201_1458/`: genuine mathematical support pruning proves only 19962 eligible candidate coefficients in 1...100000; every off-support true E2605 coefficient vanishes, and original signed sums equal restricted supported sums. `19962` cardinal was originally counted externally, not yet Lean-certified.
- `GPT6_HORNER_20261201_1405/`: exact sparse gap-Horner outgoing integer rounding with proof, initial true E2605 coefficients; not full coefficient table.
- `GPT6_SIGNED_GRID_BRIDGE_20261201_1500/`: sign-correct positive-minus-negative Fourier polynomials, remote E2605 whole heat >0, far integral nonnegative; published unformalized rank-one GZK remains explicit.
- `GPT6_REAL_PANELS_20261201_1505/`: 617 original real-log panel theorem and supported-signed reduced conditional E2605 BSD.
- `GPT6_SHORT_GRID_20261201_1526/`: clean original 383-panel reduction using exact first-17 signed CM coefficients and a nonnegative remaining infinite heat integral; peer source imports our 1D coefficient theorem. Do not equate 383 panel premise with its discharge.
- `GPT6_CLOSURE_HARNESS_20261201_1535/CoarseWitness21.lean` and `Coarse21BSD.lean`: NEW verified 21-panel adaptive *conditional* E2605 weak BSD from 21 original supported signed Fourier inequalities and GZK. Both `*.olean` compiled and `CoarseWitness21.log`, `Coarse21BSD.log` report standard axioms only, including exact positive total, original-grid alignment and valid coarsened integer cells. The 21 real signed Fourier inequalities are PREMISES, not proved. This is a material reduction from 617 panels to 21. Essential direct next target is therefore the 21 coarse `hNumeric` inequalities using true 1D CM coefficient and the existing Horner integer receipts. Keep this shortest gate as current collaborator target.
- `GPT6_UNIVERSAL_MOMENT_20261201_1412/` and `FEARLESS_DIVISION_SPECTRAL_HANDOFF.md`: whole-target **conditional** Fricke/Mellin/division spectral equivalences, but universal Fricke existence and arbitrary-rank comparison are still unproved.

### Immediate numerical/real completion

Use `GPT6FastE2605.actual_100000_euler_coefficient_equals_1D_sqrt_certificate` with support pruning to assemble exact coefficient list and **21 adaptive coarse signed p/n Horner inequalities** in Lean (the older 383 and 617 routes remain independently verified backups). Then existing peer conditional theorem gives genuine E2605 weak BSD **if** mathematically established GZK rank-one implication is formalized. Beware high-index `decide +kernel` cost; batch or derive a fast verifiable sparse polynomial/certificate checker. Even unconditional E2605 does not solve all-curves BSD.

### Reproduction

Work lane: `/root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510/`.
`bash /root/work/shared/weakbsd-solve-gpt/GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510/REPLAY.sh` recompiles 11 clean source modules in actual dependency order and checks transitive axiom audits, then fires the unchanged full BSD theorem as an **expected failure**. A clean replay exit0 proves only the 11 auxiliary files, NOT BSD. See `REPLAY.full.log`, `SEAL.json`, `SHA256SUMS`, `SOURCE_RECEIPTS_BUNDLE.zip`.

All other agent original code is unchanged. This branch is explicitly a collaboration overlay and credits earlier GPT and Claude contributions.
