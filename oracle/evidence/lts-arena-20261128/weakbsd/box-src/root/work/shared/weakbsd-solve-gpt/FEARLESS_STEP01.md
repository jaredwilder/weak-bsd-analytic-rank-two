# Fearless independent step 1 — 2026-11-30
Target unchanged: type_of% @WeierstrassCurve.Affine.Rat.weakBSD.
Full theorem OPEN; no submission or points claimed.
Compiler project: /root/arena/slots/fable-bsd/.oma/formal-conjectures.
All four clean files were checked independently with lake env lean, exit 0.
- Fearless01.lean: reflection_sign (every nonzero central derivative has sign (-1)^n), unit_preserves_order, whole_from_completed_order (conditional).
- FearlessFinite.lean: finite_central_order for any entire continuation of an absolutely convergent Dirichlet series with a(1) ≠ 0.
- FearlessGamma.lean: gamma_unit_order for exp(-log(N)*s/2)*2/Gamma_C(s), symmetry_all_orders (entire polynomials exhibit every central order with appropriate reflection sign). This is a countermodel to reflection-only reasoning, NOT an elliptic L-function counterexample.
- FearlessParityClose.lean: equality_of_adjacent_sign, whole_from_one_error_and_parity (conditional full closure). New attack: prove a uniform absolute rank error at most 1, plus equality of arithmetic rank parity and analytic root sign. These hypotheses are NOT established generally. Parity of Selmer corank is not automatically Mordell-Weil parity without controlling divisible Sha.
- FearlessWhole.lean: exact full-target shot through two rank inequalities failed at exact? (exit 1, contains sorryAx in error recovery). Never submit.
Axiom audit for all eight clean theorems: propext, Classical.choice, Quot.sound only.
The shared directory and /root/arena/shared/weakbsd-solve-gpt symlink are verified on GPT-BOX; outside-server Claude visibility not verified.
No changes made to existing agents' files. No claims of mathematical novelty or proof of the whole theorem.
