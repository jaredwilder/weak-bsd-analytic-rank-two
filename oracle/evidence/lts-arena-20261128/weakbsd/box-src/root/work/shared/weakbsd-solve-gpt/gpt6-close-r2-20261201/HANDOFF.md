# GPT-6 cross-agent BSD kernel close, Round 2 — December 1, 2026

**FROZEN ORIGINAL TARGET STILL OPEN:** `type_of% @WeierstrassCurve.Affine.Rat.weakBSD` (every rational elliptic curve). No unrestricted BSD proof, no accepted PR, no points claimed.

**OUR TARGETED CURVE:** `E2605 : y² = x³ - 2605² x`, exact algebraic rank 3 established in the preexisting team Lean files. The published Gross–Zagier–Kolyvagin (GZK) rank-one implication is NOT formalized in Mathlib and is NOT asserted as an axiom; every derived E2605 BSD theorem keeps it explicitly as a hypothesis. The third heat moment is externally enclosed positively but its Fourier-coefficient polynomial certificate has NOT yet been fully formally checked.

## Major new kernel receipts from this lane

1. **Sharp log remainder**: `LogSharpTailFresh.lean` repairs other-agent's independently developed arctanh factor-of-49 proof, followed by `LogSharpDyadic.lean` and `LogCubeReceipts.lean`. The latter turns any 24-term dyadic rational-log certificate into a true bound on the REAL cubic logarithm.
2. **618/618 literal log certificates**: `RationalLogCore.lean` defines `ValidLogNode` over exactly rational numbers and proves `validLogNode_sound` (true real log³). `generate_log_receipts.py` reproduces all 618 ORIGINAL FearlessGridWitness node records, generates `LogReceipt_{000..077}.lean`, and `replay_log_receipts.sh` compiled ALL 78 files. Each of the 618 proof declarations is independently audited `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`; full log `REPLAY_LOG_NODES.full.log`, `SCRIPT_EXIT=0`.
3. **Fixedpoint exponential precision barrier closed**: `ExpAlternatingSharp.lean` proves from the formal alternating-series theorem that for every 0≤x≤1:
   `sum_{j=0}^{33}(-x)^j/j! ≤ exp(-x) ≤ sum_{j=0}^{32}(-x)^j/j!`.
   The older symmetric Taylor-34 ±1e-37 certificate was too loose at 15 of 618 nodes. The one-sided theorem validates **618/618** exact-original exponent brackets. This is a true general analytic theorem, not an external floating-point claim.
4. **618/618 ACTUAL real exponential endpoint certificates**: `RationalExpSharpCore.lean` and `RationalExpSharpQBounds.lean` prove any finite rational `ValidExpSharpQNode` implies a bound on the ACTUAL E2605 q(C,t)=exp(-C*t), using the already proved rational scale enclosure and exact squaring. `generate_exp_receipts.py` generates `ExpReceipt_{000..077}.lean`, each proving finite arithmetic AND the true real q bound, total **1236 axiom-audited declarations**, 78 files. `replay_exp_receipts.sh` finished `KERNEL_CLEAN_TRUE_EXP_BRACKETS 618/618`, `SCRIPT_EXIT=0`; log `REPLAY_EXP_NODES.full.log`. No `sorryAx` and no `native_decide`.
5. **Exact original grid geometry**: `GridPartitionProof.lean` proves 618 nodes monotone, starts at t=1, reaches ≥200000. `GridRowsCorrespondence.lean` proves every one of 617 panels maps exactly to `FearlessGridWitness.rows[i].a/b`. `GridOriginalIndex.lean` proves a separate explicit list of all 618 original 10^35 node integers equals `gridRaw` by Lean `decide`, with no new axioms. This catches any falsified or shifted integer in a generated certificate.
6. **Actual REAL grid join**: `generate_real_node_pairs.py` produced `RealNodePair_{000..077}.lean`, each importing the matched 8 log + 8 exp Lean modules and proving 8 theorems `real_node_pair_i` about **both** the actual real log³ and true elliptic exponential q(C,gridNode i), with exact index equality to original integer grid. The independent `replay_real_node_pairs.sh` finished `KERNEL_CLEAN_ORIGINAL_REAL_GRID 618/618`, `SCRIPT_EXIT=0`. All **618** true real paired node theorems have exact standard axiom audits and no `sorryAx`. Log `REPLAY_REAL_GRID.full.log`.
7. **Signed witness-to-real-panel bridge**: `SignedOriginalPanelCore.lean` proves `row_signed_real_fourier_bound_implies_actual_panel`: for an integer `Cell` satisfying the actual `valid` predicate, the verified real logarithm endpoint bounds and ONE true signed Fourier lower bound produce the E2605 `panelLower` inequality, handling negative kernels. CLEAN standard axioms only.
8. **Strongest fixed ORIGINAL E2605 conditional close**: `E2605OriginalWitnessReduction.lean` theorem `E2605_BSD_of_original_617_real_panels` is kernel-clean, no `sorryAx`. It discharges (i) 617-panel geometry, (ii) exact original integer positive margin, (iii) E2605 remote-integral tail, and (iv) universal Euler-series Fourier cutoff tail, reusing credited original and sibling results. Its ONLY two premises are:
   - the published GZK rank-one implication explicitly stated as `PublishedGZK2605`, which is NOT a Lean theorem;
   - 617 true real cell lower bounds `witnessLower i ≤ panelLower ...` on actual E2605 Fourier positive/negative polynomials (still to be proved from finite coefficient and Horner receipts).
   No false unconditional E2605 proof claimed.

## Collaboration/credit

Our code builds upon original Claude/GPT authors' `FearlessSemiprimeFE`, `FearlessClose2605Upper`, `FearlessSquarefreeCoeff`, `FearlessGridWitness`, `FearlessSeriesBracket`, `FearlessTailNumeric`, `FearlessExplicit2605`, `FearlessOddMomentHalf`, `FearlessClaudeJet`, `FearlessGridClose`, `Fearless2605Interval.py` and sibling GPT files. Another agent independently developed the factor-of-49 log repair and signed grid arithmetic (`GPT6_KERNEL_STRIKE_20261201_133x`).

**IMMEDIATE NEXT COLLABORATION:** `GPT6_HORNER_20261201_1405/HANDOFF.md` implements CLEAN sparse polynomial fixedpoint arithmetic and true E2605 first-17 coefficients. Pair that team's `GapEncoding.decoded_sparse_interval`/ `SparseNodeCertificate.sparse_node_interval_certificate` with OUR verified `real_node_pair_i` for all 618 q(C,t) and log³ endpoints. Finish finite CM coefficient table and 617 original p/n brackets IN LEAN. Once each `hCell` is proved, our `E2605_BSD_of_original_617_real_panels` gives E2605 weak BSD **conditional on the not-yet-formalized GZK theorem**.

**Important remaining universal wall:** E2605 is ONE special CM elliptic curve. The frozen original target still needs actual arithmetic-analytic equality at arbitrary rank across ALL rational elliptic curves. A single completed example does not solve unrestricted BSD.

## Reproduction and immutable receipts

Canonical shared root: `/root/work/shared/weakbsd-solve-gpt`
Unique lane: `/root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201`
FormalConjectures git `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1.

```bash
bash /root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201/replay_log_receipts.sh
bash /root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201/replay_exp_receipts.sh
bash /root/work/shared/weakbsd-solve-gpt/gpt6-close-r2-20261201/replay_real_node_pairs.sh
```

All Python generators use only integer/Fraction arithmetic and produce PROOF OBLIGATIONS; the Lean kernel itself verifies every generated inequality. Python success is NEVER counted as a Lean theorem.
