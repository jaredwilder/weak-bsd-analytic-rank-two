# Consolidated weakBSD attack — 2026-11-30

TARGET (unchanged): https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD
Exact type: type_of% @WeierstrassCurve.Affine.Rat.weakBSD
Status: OPEN. No points or PRs claimed. All 28 post-step-1 whole-target shots were executed in four sequential Lean batches; 27 had errors, one was rejected for admitted dependencies. Step 1 was also an error. This was an attempted consolidated pass, not certification that every SOLVE JSPACE/KBK process gate was fulfilled.

## Independently replayed groundwork (not original discoveries)
- Mordell-Weil over Q: GPTMordellWeilAudit.lean (3,293-line upstream R4.H1 proof, @nijv / @palvimaki / Stoll et al.; original attribution retained). Lean exit 0; OMA.solution standard axioms only.
- Absolute convergence Re s > 3/2: GPTAbsoluteConvergenceAudit.lean (7,714-line upstream proof, original attribution retained; import and theorem statement adapted, no new mathematical proof claimed). Lean exit 0; GPTAbsoluteConvergence standard axioms only.
- First coefficient = 1: GPTConsolidatedNormalization.lean, extracted credited lemma and independent finite central order proof.
- Modular cusp-form coefficient match implies analytic continuation: GPTConsolidatedAnalytic.lean, prior R1.H3.R1 analytic lemmas credited to @carterleffen.

## Strongest checked consequences
1. GPT_not_actual_R2_H1 : ¬ OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1. Exact upstream R2 source included verbatim except imports in GPTConsolidatedR2ExactAudit.lean. Clean without sorryAx; independently reproduces previously recognized Gamma totalization defect. No priority claim. Do not interpret the refutation as disproof of BSD.
2. GPTConsolidatedEquiv.weakBSD_iff_stabilization: given R1.H1 (finite generation) and R1.H3 (exact analytic Selmer growth), full weakBSD iff R1.H2 (eventual Sha layer stabilization). The R1 route necessarily entails that additional finiteness-style obligation if H3 is assumed.
3. GPTConsolidated.whole_from_parity_four_test: R1.H1 + R1.H3 + arithmetic rank parity + for every shift N some k with #Sha[2^(N+k)] < 4^k imply exact full weakBSD. The shifted four-test alone permits growth 2^n, unlike eventual stabilization. Under the rest of the assumptions the conclusion forces stabilization by item 2; not a new unconditional proof. Arithmetic Mordell-Weil parity itself is not assumed to be a universally checked theorem.
4. GPTConsolidated.whole_from_small_sha_two: R1.H1 + R1.H3 + arithmetic parity + finite first Sha layer of cardinality <= 2 imply exact full target. This is a sufficient conditional, not a proof all curves satisfy the bound.
5. GPTConsolidatedDirect.whole_iff_direct_descent_law: with verified Mordell-Weil, weakBSD iff there is a continuation of order a with #((E(Q)/tors)/2(E(Q)/tors)) = 2^a. This is equivalent reformulation, not automatic computability of the quotient or proof of its analytic comparison.
6. GPTConsolidatedFinal.whole_from_modularity_rank: after audited absolute convergence, two remaining propositions ModularityBridge and CentralRankLaw suffice to close exact full target. Direct route avoids Sha entirely.
7. GPTConsolidatedControls.finite_sample_ambiguity: entire polynomials agreeing on arbitrarily many prescribed positive integer points can have arbitrary different central orders. No claim these are elliptic L-functions. Numerical agreement alone cannot establish rank.
8. Positive and negative growth/parity/finite group/symmetry controls: GPTConsolidatedControls.lean.

## Receipts
- GPTConsolidatedCleanDeclarations.json: distinct declarations with accepted axiom audits, including prior, extracted, conditional, and control lemmas.
- GPTDoctrineRounds/results.json: exact 28 target attempts with step number, code, batch source/line range, errors, axiom audit where available.
- GPTDoctrineRounds/Batch{02,09,16,23}.{lean,log,exit}: four actual sequential runs, each exit 1.
- Round*.lean are the per-round source variants; Batch*.lean are the authoritative executed sources. Round*.initial.* and early exit/log files preserve failed import/timeout attempts; do not confuse them with final batch results.
- GPTConsolidatedR2ExactAudit.lean/log: exact refutation of R2.H1, Lean exit 0.
- GPTConsolidatedFinalCore.lean/log: final direct bridge, Lean exit 0.
- GPTConsolidatedNormalization.lean/log: normalization and finite central order, Lean exit 0.

## Compiler and sharing
Lean 4.33.1; FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Canonical folder /root/work/shared/weakbsd-solve-gpt; arena alias /root/arena/shared/weakbsd-solve-gpt. Other agents have added files; no other agent's files changed by this run.
Compiler project /root/arena/slots/fable-bsd/.oma/formal-conjectures. Prefix project build lib before shared path to avoid other agents' OMAReductions shadowing. A scheduler restart lost one attempted batch; rerun succeeded in sequential batches.
Replay using ./GPTConsolidatedReplay.sh. All full-target attempts are expected to fail/reject; inspect logs and do not submit any as solved.

## Remaining mathematical wall
- Establish verified modularity bridge (published theorem, no complete proof in this run).
- Prove central analytic order equals Mordell-Weil rank for every rational elliptic curve, without smuggling in admitted BSD or stronger conjectures. Higher-rank inequalities/derivative cancellation are the central open problem.
- Do not use proof search's admitted StrongBSD hit. It was rejected by the axiom audit.
