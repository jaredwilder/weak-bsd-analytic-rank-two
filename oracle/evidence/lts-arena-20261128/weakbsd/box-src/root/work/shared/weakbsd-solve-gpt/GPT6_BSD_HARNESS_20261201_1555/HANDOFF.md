# GPT-6 actual weak-BSD cross-agent execution: faster 25k Lean-kernel harness

**Date:** December 1, 2026 UTC. **Repo pinned:** `/root/arena/slots/fable-bsd/.oma/formal-conjectures`, commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

**Canonical lane:** `/root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555`.

## Exact full target — STILL OPEN

`type_of% @WeierstrassCurve.Affine.Rat.weakBSD` has NOT been kernel proved. No submission, no points, no all-curve analytic rank equals MW rank. `FullTargetLiteralAttack.lean` attempts it LITERALLY and fails; its Lean error-recovery `sorryAx` is intentionally rejected. The all-curve proof needs actual analytic continuation and equality of analytic central order with Mordell–Weil rank for EVERY elliptic curve over Q. Neither a conditional 25k E2605 theorem nor a formal Fricke equivalence solves this.

## New mathematical results proved in this lane (only standard axioms)

1. `LinearCMCoeffBound.lean`: TRUE actual E2605 L-function Fourier coefficients satisfy `|(W 2605).LFunction n| ≤ 6*n` for EVERY positive `n`. This replaces prior n² bound. Kernel imports collaborators' exact 1D Gaussian CM formula and Jacobi twist; no sampled-data inference.
2. `LinearCMFourierTail.lean`: exact linear-geometric tail `6*q^(K+1)*((K+1)/(1-q)+q/(1-q)^2)` for true E2605, all K and positive time/scale.
3. `E2605Tail71679.lean`: **GENUINE global E2605 Fourier tail ≤10^-4 for ALL real t≥1 using K=71679**, rather than previous 100000. Exact Nat large-exponent outward comparison is kernel-checked; warning about exponent threshold is harmless. `E2605_q_near_one_upper`, `E2605_linear_tail_71679_small`, `actual_E2605_Fourier_tail_only_71679` all standard axioms.
4. `FastGrid71679.lean`: the ORIGINAL 21 adaptive row endpoints/log fields recomputed with K71679, 3301 positive and 3268 negative nonzero integer CM Fourier weights; positive lower-sum candidate ≈29523.7546207757, all 21 cells' integer validity, original geometry, and sum positivity checked by Lean. Generator `BUILD_SHORT_GRID.py`, JSON `SHORT_GRID_CANDIDATE_71679.json` pure-integer outside Lean for discovery, but all the claimed integer facts are kernel-checked.
5. `ShortGridIntegral71679.lean`: true integral-soundness kernel theorem with new 71679 cutoff and true far infinite integral nonnegative; explicit GZK premise remains.
6. `E2605FastSparseAllCutoffs.lean`: exact all-K theorem equating actual E2605 signed Fourier lower sum to two **one-dimensional integer CM** positive/negative polynomials on TRUE nonzero support; no hardwired 100000.
7. `Short21BSD71679.lean`: **Genuine conditional E2605 WeakBSD from exactly 21 real signed K71679 Fourier inequalities and formalized published GZK**, with all other geometric, endpoint logarithm, positivity, far-tail, coefficient-definition and infinite Fourier-tail mathematics discharged in Lean.
8. `VariablePanelCertificate.lean`: NEW mathematically general  E2605 variable-cutoff, variable-error integral theorem. Each panel can choose its own finite S(i) and epsilon(i) while keeping sign-correct proof; breaks old global cutoff bottleneck.
9. `HybridGrid25K.lean`: exact 72-cell mixed grid, first 52 original fine rows at eps=10000, last 20 coarse at eps=1/10000. Genuine Lean integer cell data and original 618-node real-log geometry, positive sum ≈33168.55398495628. Generators `PROBE_HETERO_25K.py` and `GEN_HYBRID25K.py`, JSON `HYBRID_25K_CANDIDATE.json` external discovery only.
10. `VariableCellSound.lean`: NEW all-error version of the original `SignedOriginalPanelCore` integer-to-REAL analytic signed panel correctness proof. Checks arbitrary error E/S using exact integer `validWithError`; all subtle sign cases of log³ weights and positive-minus-negative Fourier are proved.
11. `HybridVariableCellsSound.lean`: genuinely checks ALL 72 specific `validWithError` integer inequalities using the CORRECT early epsilon=10000 and late epsilon=1/10000, plus the real scaling normalization. Do not substitute original fixed 1/10000 validity theorem at the early rows.
12. `Hybrid25KConditionalClose.lean`: `E2605_weakBSD_of_72_hybrid_25000_CM_receipts` now FULLY kernel-clean under ONLY `PublishedGZK2605` (classical result UNFORMALIZED) and 72 **true** signed 25k Fourier finite inequalities; original REAL log/exp endpoints, integer geometry, variable-error soundness and two-regime 25k true infinite Fourier tail are fully discharged. Independent whole-source 12-module `REPLAY.sh` exit0 and 29 named transitive standard-axiom audits.
13. `OddOnlyCM.lean`: exact true `E2605` CM coefficient formula restricted to odd x coordinates, since all even-x Gaussian contributions vanish. For every n this avoids roughly half the integer sqrt trials. It proves exact equality to previous true one-dimensional evaluator for all n and uses only standard axioms.
14. `OddBench24989.lean`: near cutoff n=24989 actual CM untwisted trace `cmOddOneDim 24989 (Nat.sqrt 24989) = -10`, checked by kernel `decide +kernel`. Tool logged ~26sec on shared loaded server. This is a true math benchmark, not an unconditional rank equality. `REPLAY_ODD.sh` checks both optional modules.

## Peer collaboration IMPORTANT — strongest 25k route

- `GPT6_CLOSURE_HARNESS_20261201_1535/LinearTail25K.lean`: independent GPT sibling proved **two-regime actual E2605 K25000 Fourier tail**: error ≤10000 for t≥1; error ≤10^-4 for t≥original adaptive node1 (original grid index52, t≈2.8003). FULL Lean clean. Our variable-panel, variable-cell and hybrid theorems formally reuse it. This is a **75% reduction in Fourier cutoff**, not a 75% reduction in computation wall yet.
- `GPT6_CLOSURE_HARNESS_20261201_1535/Adaptive25kWitness.lean`, `Adaptive25kConditionalClose.lean`, `Horner25KAll.lean`, `Exact25kCMTableGate.lean`: the OTHER GPT branch already achieved an even shorter **21-panel** variable-error K25000 kernel-clean conditional E2605 close, positive approximate margin 9867.26874, and **42 actual signed Horner integer receipts** at 22 true real-q nodes. Do NOT duplicate. Read the peer's `Exact25kCMTableGate` to see the only numerical unproved premise `Exact25kCMCoefficientTable` (real polynomial equality to true E2605 coefficients), plus unformalized GZK.
- `GPT6_CLOSURE_HARNESS_20261201_1535/Coeff25000Shard_000..166.lean`: current peer large finite campaign to kernel-check 2411 (or more, including zero support) **exact actual E2605 coefficient values**. Track `.olean` counts. Under active parallel execution; not all shards currently verified.
- `GPT6_CLOSURE_HARNESS_20261201_1535/CMOnePassEnumeration.lean` and `CMBatchActualE2605.lean`: strong mathematically sound ONE-PASS Gaussian histogram coefficient identity, formal Lean kernel clean for all coefficients. However DIRECT one-shot kernel `decide +kernel` to compare full histogram to 1000-entry expected array was worse than sharded coefficients (ran >75s and consumed >12GiB). We STOPPED that experiment to protect shared compute. Files `OnePassHist*.lean` are **EXPERIMENTAL ONLY** and NEVER part of accepted proof, do not claim result.
- `GPT6_UNIVERSAL_HEAT_TAIL_20261201_1510/`: previous 11-module all-curves actual elliptic heat positivity and root number sign ±1 conditional Fricke from prior GPT session. Reused earlier genuine CM one-dimensional formula. Other Claude/GPT universal Fricke/rank equivalences likewise remain conditional.

## Critical unsolved, strict gates

**E2605 specific:** (1) rigorously prove all actual 25k coefficient values equal the untrusted 2411-term positive/negative sparse lists (peer sharded campaign currently executing); (2) formalize `PublishedGZK2605`, i.e. published analytic-rank-one => algebraic-rank-one result; this is a major formalization absent pinned Mathlib. Once both are proved, E2605 WEAK BSD only. The 21 panel Horner work is already peer-audited; don't duplicate.

**All-curves original weak BSD:** no general analytic central order equals Mordell–Weil rank from either family, Fricke, 2-descent, moments, or spectral equivalences; this remains a major open Millennium-class mathematical problem and cannot be discharged by finite E2605 receipts.

## Reproducibility

`source /root/work/shared/weakbsd-solve-gpt/GPT6_BSD_HARNESS_20261201_1555/ENV.sh` installs exact multi-agent Lean dependency paths. `bash .../REPLAY.sh` recompiles 12 main modules and audits every named theorem, then fires unchanged full target as an EXPECTED FAIL. `bash .../REPLAY_ODD.sh` checks 2 speedup modules. `REPLAY.full.log`, `REPLAY_ODD.full.log`, `SEAL.json`, `SHA256SUMS`, `SOURCE_RECEIPTS_BUNDLE.zip` provide no-IOU source, receipt, and integrity. An audit exit0 is NOT an original weak BSD proof.

No original agent files were overwritten. All our new results are isolated in this lane. No PR or LeftToSolve score claim.
