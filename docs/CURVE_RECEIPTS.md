# Curve proof and compiler-receipt register

**December 12, 2026 · third-pass consolidation**

The historical vault lists 20 distinct curves; E34 from the December 3 research stack adds one distinct rank-two curve. The combined register has nine rank-zero, six rank-one and six rank-two curves. The separate C27 proof belongs to the four-curve 36a class and is not counted twice.

All 21 curve closures are now covered by directly inspected archived final standard-axiom prints: 17 individual endpoints and the four-curve 36a conjunction. All compiler evidence is archived evidence, not a new local Lean invocation.

For every directly inspected final theorem, the printed set is `[propext, Classical.choice, Quot.sound]`.

| Rank | Curve or parameter | Final declaration | Source | Receipt | Observation |
|---:|---|---|---|---|---|
| 2 | 34 | `E34Cert.actual_E34_weakBSD` | [Lean](../evidence/bsd-e34-full-close-20261203/E34FullClose.lean) | [Record](../evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) | Final axiom output; original compilation also preserved |
| 2 | 41 | `E41_weakBSD_final` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/E41Final6.log.box) | Final axiom output; no compiler errors |
| 2 | 137 | `E137_weakBSD_final` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/gapiso/e137final/E137Final_c.log) | Exit 0; 32 s; CLEAN |
| 2 | 257 | `E257_weakBSD_final` | [Lean](../solve/gapiso/rank2final/E257Final.lean) | [Record](../solve/gapiso/rank2final/E257Final.log) | Exit 0; 39 s; CLEAN |
| 2 | 313 | `E313_weakBSD_final` | [Lean](../solve/gapiso/rank2final/E313Final.lean) | [Record](../solve/gapiso/rank2final/E313Final.log) | Exit 0; 43 s; CLEAN |
| 2 | 353 | `E353_weakBSD_final` | [Lean](../solve/gapiso/rank2final/E353Final.lean) | [Record](../solve/gapiso/rank2final/E353Final.log) | Exit 0; 48 s; CLEAN |
| 1 | 5 | `E5_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) | Exit 0; final axiom output |
| 1 | 13 | `E13_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/e13close/e13close.lean.out) | Final axiom output; no compiler errors |
| 1 | 29 | `E29_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937_result.log) | Exit 0; 101 s; CLEAN |
| 1 | 37 | `E37_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close2937/close2937_result.log) | Exit 0; 101 s; CLEAN |
| 1 | 53 | `E53_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361_result.log) | Exit 0; 252 s; CLEAN |
| 1 | 61 | `E61_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/close5361/close5361_result.log) | Exit 0; 252 s; CLEAN |
| 0 | 32a1 | `W32_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a1_weakBSD_CLEAN.out) | Exit 0 |
| 0 | 32a2 | `E32_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/s7t4_E32_weakBSD_CLEAN.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/race/E5_weakBSD_CLEAN.out) | Axiom output in E5 development; source also preserved separately |
| 0 | 32a3 | `W33_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a3_weakBSD_CLEAN.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a3_weakBSD_CLEAN.out) | Exit 0 |
| 0 | 32a4 | `W34_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a4_weakBSD_CLEAN.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/race/W32a4_weakBSD_CLEAN.out) | Exit 0 |
| 0 | 3 | `E9_weakBSD_v4` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.lean) | [Record](../oracle/evidence/lts-arena-20261128/weakbsd/solve/e9g/e9g_full.log) | Final axiom output; no compiler errors |
| 0 | 36a (4 curves) | `class36_weakBSD` | [Lean](../oracle/evidence/lts-arena-20261128/weakbsd/solve/class36_weakBSD_CLEAN.lean) | [Final log](receipts/36a/class36_close2.log) · [Class replay](receipts/36a/c36class.log) | Four-conjunct unconditional source and two original standard-axiom reports; zero compiler errors |

## The 36a class

The terminal source establishes a conjunction of the four actual `WeakBSD` predicates, for the curves with equations $y^2=x^3+1$, $y^2=x^3-27$, $y^2=x^3-15x+22$, and $y^2=x^3-135x-594$. It contains the final `#print axioms class36_weakBSD` command. The separate [C27 proof](../oracle/evidence/lts-arena-20261128/weakbsd/solve/c27_weakBSD_CLEAN.lean) and [C36 proof](../oracle/evidence/lts-arena-20261128/weakbsd/solve/c36_weakBSD_CLEAN.lean) have their [original C27 receipt](receipts/36a/c27_close.log) and [original C36 receipt](receipts/36a/c36_close.log). [Receipt provenance](receipts/36a/README.md).

## Additional source replays

- [E137, E257 and E313 independent historical final-source replays](../stage2/2026-12-03/PASS6_FRESH_KERNEL_REPLAYS.md), with raw logs, source manifests and harness.
- [E34 original compilation](../evidence/bsd-e34-full-close-20261203/receipts/fullclose.log), [shared replay](../evidence/bsd-e34-full-close-20261203/receipts/final_shared_replay.log) and [115 audited endpoint labels](../evidence/bsd-e34-full-close-20261203/MANIFEST.json).
- [Original historical vault](HISTORICAL_README_2026-12-11.md) and [full research atlas](RESEARCH_ATLAS.md).

The recorded builds use existing pinned compiled dependencies. No complete source-to-kernel rebuild was performed during this repository consolidation.
