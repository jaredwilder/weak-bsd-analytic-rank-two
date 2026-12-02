# Dec 2 direct BSD hard-wall attack: ACTUAL E2605 rational continuous rank THREE and finite-normal seed/test coset

**Status: original universal Birch–Swinnerton-Dyer NOT solved; special E2605 H1=0 NOT solved.** This is a genuine unconditional five-Lean-module arithmetic advance, with direct failures of both actual targets independently retained as falsification receipts.

Canonical worktree `/root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_BSD_GLOBAL_KUMMER_HARDWALL_20261202_1620/` and pinned formal-conjectures SHA `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean v4.33.1.

## Start from the newest cross-session facts, not old assumptions

- **Major new peer numerical closure**: `CROSS_CLOSE_MORNING_20261202/FinalAuxClose.lean` ACTUALLY kernel compiles `CrossCloseLattice.actual_E80755_analytic_rank_zero` for the real Hasse–Weil L-function of W80755, `#print axioms` only standard axioms. The 201-block certificate peer job `1b3c395e70` completed exit 0. This is the -31 auxiliary twist and is NOT E2605's first moment H1, nor full BSD.
- `GPT62_MORNING_INDEPENDENT_20261202/K71FrobeniusCoset.lean`: rational absolute Galois outside-quadratic finite coset, conditional on two appropriate independent continuous classes, parity, eigenfunctional. Does not produce primes/Frobenius by arithmetic Chebotarev.
- `CROSS_CLOSE_MORNING_20261202/CM71Kummer.lean`: original rank-three E2605 rational Kummer injection over Q(sqrt(-71)), continuity, 27-element cardinal lower bound, conditional two-prime Selmer contradiction. `CM71Selection.lean`: cohomological pair selection on actual K71 residual torsion under independent-class and continuity assumptions.
- `GPT6_MORNING_SELMER_P3_CM71_20261202_1530`: actual K=-71 7-order prime ideal class, 7 actual conductor-N Heegner geometric CM points, infinitely many p≡11(mod237708) with actual 3||#E2605(Fp). Does not prove whole h(K71)=7 or global Heegner Galois height relations.

## What the NEW 5 modules ACTUALLY prove

1. `KummerTwoIndependentFromRank3.lean` — generic cardinal/line-injection lemma and actual **two F3-linearly independent rational Kummer classes** over K71, **both in continuous H1**. This discharges the earlier demand for a *hypothetical independent pair*, using genuine E2605 rank-three MW.
2. `KummerThreeIndependentFromRank3.lean` — generic 10-element pigeonhole versus 9-element 2-generator subspace; actual **THREE linearly independent rational Kummer cohomology classes** over K71, all belonging to the true continuous H1 submodule. No vector dimension black box or chosen synthetic classes.
3. `ActualRationalContinuousCocycles.lean` — extracts actual TWO locally constant cocycle REPRESENTATIVES from continuous H1, proves their cohomology classes are independent. Removes an abstract assumed-representative assumption from genuine K71 cohomology selection.
4. `ActualK71FiniteNormalSelection.lean` — from actual 9-element E2605 residual 3-torsion constructs an honest nonzero F3-linear functional, then instantiates peer `K71_seed_test_finite_coset` on **the actual rational Kummer classes**. New theorem `true_E2605_K71_finite_normal_SEED_TEST_from_rational_points` has NO independent-class, continuity, or nonzero-functional assumptions. It proves existence of finite **normal extension E/K71** and n in genuine residual action kernel such that every element of n*E.fixingSubgroup has projected actual rational Kummer evaluations **1 for c** and **0 for d**. This is NOT a rational Q-Galois outside-quadratic inert square, and does NOT assert arithmetic Frobenius or a Selmer bound.
5. `RankTwoSelmerHardWall.lean` — `true_E2605_K71_rational_Kummer_image_not_two_generated` proves for ANY u,v in actual K71 H1 there exists a genuine rational Kummer class outside their F3-span (rank3→card27 vs span≤9). **KEY HARNESS OPTIMIZATION**: actual E2605 H1=0 (and the original E2605 NumberField.WeakBSD target) already follows if ONE can prove that nonzero H1 forces the rational Kummer image into ANY TWO-generated H1 subspace; the published Gross–Zagier–Kolyvagin rank-one upper bound is stronger than needed. Exact checker-clean conditional theorem `true_E2605_weakBSD_of_ONLY_rank_two_global_control` visibly takes this nonzero-first-moment⇒2D-global-control as a HYPOTHESIS, not an axiom or fact.

All 12 named endpoint `#print axioms` audits involve only `[propext,Classical.choice,Quot.sound]`. See `REPLAY.sh`, `REPLAY.full.log`, `SHA256SUMS`, `PEER_SHA256SUMS`, each `.lean/.olean/.replay.log`. Peer direct files are SHA-locked but full transitive dependency manifest/rebuild is not claimed. No `sorryAx` in production code/proofs.

## Direct full hard-wall experiment (FAILED; do not import)

`EXPERIMENTAL/FullBSDDirectKernelProbe.lean/.log` compiled as a separate NEGATIVE file, Lean exited code 1:

```
  true_E2605_H1_unconditional_hardwall
  true_E2605_WeakBSD_unconditional_hardwall
  true_universal_weakBSD_unconditional_hardwall
```

All three attempts fail `exact?`, and each rejected error-recovery `#print axioms` includes `sorryAx`. The unrestricted target's `exact?` suggests the *original admitted Lean theorem*, NOT a proof; audit rejects it. This negative source is never imported into the production package. **No original universal BSD proof, no E2605 unconditional rank3 analytic theorem, no PR/points.**

## Exact remaining wall (tighter than earlier rounds)

**For the actual curve E2605**, formalize:

```
H1(E2605) != 0 ->
  exists u v : H1(R71),
    forall x : E2605(Q)/3E2605(Q),
      K71RationalKummer(x) in span_F3{u,v}.
```

This is strictly WEAKER than the usual published analytic-rank-one ⇒ Selmer rank1 theorem; dimension≤2 already contradicts the THREE independently kernel-proved continuous rational Kummer classes. Need actual bridge from analytic nonzero H1 to a normalized algebraic Heegner point/height (Gross–Zagier), actual global p3 Euler system & local Tate duality/reciprocity, suitable Frobenius prime realization (Chebotarev / arithmetic extension constraints), and rank≤2 Selmer control. H1≠0 does NOT itself produce this via Gaussian character Fourier identities or local point count. Unrestricted all-rational-curves BSD remains independently a Millennium problem; E2605 special case alone would not prove it.

## Reproduce

```
bash /root/work/shared/weakbsd-solve-gpt/GPT6_DEC2_BSD_GLOBAL_KUMMER_HARDWALL_20261202_1620/REPLAY.sh
```

The replay pins the base git SHA, SHA256-checks 5 own source files and 10 direct peer source files, rebuilds all five Lean modules in dependency order, forbids compiler error and `sorryAx`, and checks all 12 explicit axiom-audit names. A passing exit-0 and terminal sentinel in `REPLAY.full.log` is required; do not infer passing only from script existence. All accepted modules are useful to collaboration; user intent is FULL close and nothing in this handoff should be mistaken for it.

## New cross-agent work verified during this strike (2026-12-02 16:27 UTC)

- `GPT6_MORNING_TRUE_AUX80755_PRODUCT_20261202_1622/AuxProductActual.lean` separately kernel compiled `actual_E2605_E80755_twist_product_full_analytic_gate`: there exists a genuine Hasse–Weil continuation for E80755 with `Laux(1) ≠ 0` and the **analytic product's** first derivative at 1 vanishes iff E2605 actual first Mellin heat moment H1=0. The product is explicitly defined as L_E2605(s)*L_E80755(s); it is NOT proved to equal a genuine K71/K31 basechange L-function without the actual Euler factorization. Does NOT prove H1=0 or GZK.
- `CROSS_CLOSE_ARITHMETIC_20261202/ArithmeticFrobenius.lean` separately kernel compiled the exact conjugate-Frobenius transport on actual ideal prime arithmetic, and a finite-rational-field prime realization conditional on explicit `PrimeRealization` (Chebotarev) premise. Arithmetic prime existence **is not proved**; it remains a named hypothesis. `LocalComparison.lean` derives finite-singular comparison from explicitly stated local reduction and Heegner hypotheses, not from assumptions-free E2605 arithmetic. `ResidualFrob.lean` was being developed at the time checked, not relied on here.

## Independent replay completion

Job `793e4e8d5d` finished exit code **0**, five source-pinned Lean modules recompiled, twelve named endpoint axiom audits found, no compiler `error:` and no `sorryAx` in production proof logs. Terminal:

```
E2605_TRUE_RANK3_THREE_CONTINUOUS_KUMMER_FINITE_NORMAL_RATIONAL_SEED_SELECTION_AND_RANKTWO_BSD_IFF_WALL__5_MODULES_12_AUDITS__KERNEL_PASS_BSD_OPEN
```

This replay does not regenerate the 201-block E80755 certificate nor independently rebuild all transitive peer `.olean`s. It verifies source hashes of selected 10 immediate peer source files and runs all five newly authored modules to completion. The user seeks the unconditional original conjecture; it remains open.
