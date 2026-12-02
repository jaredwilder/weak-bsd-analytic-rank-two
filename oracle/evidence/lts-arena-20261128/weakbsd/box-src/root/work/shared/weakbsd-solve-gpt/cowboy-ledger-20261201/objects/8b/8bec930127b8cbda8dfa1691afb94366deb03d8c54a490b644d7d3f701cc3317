# GPT-6 all-front weakBSD campaign handoff — 2026-11-30

TARGET: type_of% @WeierstrassCurve.Affine.Rat.weakBSD — **UNSOLVED**. No solution PR, points, or prize claimed.

## NEW verified material, separated from prior agents
Folder: /root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130
Report: END_TO_END_REPORT.md
Replay: REPLAY.sh; expected source receipts REPLAY.complete.log and SHA256SUMS.

### New Lean-clean results
- MeshProof: explicit rational mesh z_k=1+1/(k+1), exact meromorphic order iff eventual dyadic band along this mesh.
- DiscreteBSD: exactly original weakBSD iff genuine L-series meromorphic continuation plus eventually uniform arithmetic-vs-analytic dyadic band for #E(Q)/2^nE(Q) at these explicit mesh points. **Exact equivalence, not proof.**
- EigenformBridge: normalized weight-2 cuspform coprime multiplicativity + matching Euler p^k gives genuine entire L-series continuation.
- PrimePowerRecurrence: good-prime second-order and bad-prime first-order Hecke/Euler recurrence transfer; matching a1 and ap imply matching all prime powers.
- LocalToContinuation: combines those recurrence matches into genuine analytic continuation of E/Q. Remains **conditional** on the unproved local matching premises.
- MeshControls: positive eventual order test and an order-zero counterexample that passes a wrong single-sample band.
- FiniteMeshCounterexample: for every finite N and r>0, explicitly constructs an entire analytic-order-zero polynomial that exactly mimics an order-r monomial at *all first N+1 pairs* of the dyadic sampling scheme. Therefore finite mesh numerics alone cannot certify exact analytic rank.

### Fired but failed full-hard-target shots
- HardRankAttack.lean fails both universal inequalities between analytic order and Mordell–Weil rank (ERROR exit 1, sorryAx via error recovery).
- FullTargetAttack.lean fails the exact original theorem via DiscreteBSD equivalence; missing true continuation and universal scale band (ERROR exit 1, sorryAx). DO NOT submit.

### Main blockers, assigned work
1. Formalize the actual elliptic local Euler-factor recurrences at good/bad p in mathlib; the rational Euler product and convergence are already formally developed in the shared project.
2. Formalize weight-2 normalized Hecke eigenform coefficients including bad p for every elliptic E/Q; upstream modularity theorem has admitted proof and public IsNormalisedEigenform definition only provides good-prime traces.
3. Novel, nontrivial high-rank arithmetic-analytic equality for ALL curves; neither full inequality is known in the campaign. Scale-band reformulation is equivalent, not easier by itself.
4. Full OMA.solution must audit transitive axioms and checker exit 0. No shortcut through admitted StrongBSD/HasseWeil declarations or inconsistent R2.H1 pointwise Gamma premises.

Cite original authors for imported theorems: FearlessFinal / FearlessMeromorphic, GPTMordellWeilAudit (Mordell-Weil; @nijv et al.), GPT6Step02FullAnalyticBridge (Stepanov absolute convergence; @yhay81, @alex036), GPT62PrimeToContinuationNoHM (prior shared GPT-6 lane). The new seven-file lane above includes an axiom-clean import audit.
