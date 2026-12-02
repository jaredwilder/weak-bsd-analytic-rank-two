# weakBSD SOLVE shared handoff — 2026-11-30 — step 1/21

TARGET unchanged: https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD
Exact proof type: type_of% @WeierstrassCurve.Affine.Rat.weakBSD
Equivalent: for every elliptic E over Q, exists L with HasseWeil.HasMeromorphicContinuation E L and meromorphicOrderAt L 1 = Module.finrank Z E.Point.

STATUS: full theorem OPEN. No points claimed, no PR submitted. No axioms or sorry in the clean auxiliary proofs.

GPT canonical folder: /root/work/shared/weakbsd-solve-gpt
Claude arena alias: /root/arena/shared/weakbsd-solve-gpt (same directory on GPT-BOX; outside-box Claude visibility not verified).
Pinned compiler: Lean 4.33.1. FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Read-only compiler project: /root/arena/slots/fable-bsd/.oma/formal-conjectures.
No other agent slot was edited. Use unique filenames for concurrent work.

## Receipts

- Step01.lean/log: conditional central Taylor jet -> exact weakBSD; pointwise Gamma mirror at 2; exit 0.
- PoleObstruction.lean/log: 5 clean lemmas: mirror zeros at every 2+n; contradiction with nonzero Dirichlet normalization; actual WeakFEPair interface; reciprocal-Gamma recovery at regular points; reciprocal-Gamma entire uncompletion. All five depend only on propext, Classical.choice, Quot.sound. Exit 0.
- WholeTarget.lean/log: attempted exact unrestricted proof; exit 1, exact? fails at existence of analytic continuation with the precise Mordell-Weil-rank jet. DO NOT submit this file as proof.
- Probe.lean: exploratory checks, contains errors, not a certificate.

## Critical finding / prior art

R2 H2, H3, H4 are not genuine rank/analytic-moment results: the existing proof files in /root/arena/slots/fable-bsd/proofs/WeierstrassCurve.Affine.Rat.weakBSD.R2.H{2,3,4}.lean explicitly use False.elim from inconsistent pointwise Gamma completion. Our clean generic obstruction independently reproduces that fact; the issue was reported previously in upstream PR 116113 discussion and issues 120573, 121256, 147765. Do not claim discovery priority or reuse those H2/H3/H4 proofs as rank comparison after correcting H1. The pole-safe replacement is L(s) = completionFactor(s)^(-1) * Lambda(s). This does not itself solve modularity or BSD.
R4 exists in local fable-bsd snapshot and cleanly splits finite generation, continuation, rank equality. R3.H4.R1 uses characters and height counts; R3.H4.R2 uses truncated Taylor sums; R3.H4.R3 splits the two rank inequalities. The substantive high-rank wall persists. Recent Claude and GPT snapshots include further descendants; do not confuse a reduction with proof of its assumptions.
Current highest-priority mathematical gap: for every rational elliptic E, exact vanishing of every central derivative below its Mordell-Weil rank and nonvanishing at that rank, with genuine analytic continuation.

## Replay

Run ./replay.sh from any directory. It checks both clean files, then runs the full target attempt and records its exit code separately. The whole-target attempt is currently expected to fail. Do not substitute upstream admitted declarations. Never submit unproved statements as solutions.
