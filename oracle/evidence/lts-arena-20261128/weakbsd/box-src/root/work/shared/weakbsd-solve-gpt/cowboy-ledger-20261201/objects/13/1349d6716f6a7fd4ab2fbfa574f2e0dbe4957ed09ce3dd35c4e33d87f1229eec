# Fearless consolidated batch — 2026-11-30
TARGET: type_of% @WeierstrassCurve.Affine.Rat.weakBSD (unchanged).
STATUS: full theorem OPEN. No points claimed, no PR submitted. User authorized batching; the entire 21-step/29-reply doctrine has NOT been completed (full gates/idea counts per step were not all met). This is a substantial partial execution, not a WINNER certificate.

## Highest-value result (exact iff, no extra continuation premise)
FearlessFinal.dual_band_iff_weakBSD : FearlessFinal.DualBand ↔ type_of% @WeierstrassCurve.Affine.Rat.weakBSD
LEAN_RESULT CLEAN. Standard axioms only: propext, Classical.choice, Quot.sound.
Let D_E(n) = # E(Q)/2^n E(Q). The right-side exact problem is equivalent to existence of a genuine meromorphic continuation L and nontrivial approach filter to 1 such that, for every sufficiently late n, eventually in that filter,
 (3/4) D_E(n+1)/D_E(n) <= |L(z)/L(1+(z-1)/2)| <= (3/2) D_E(n+1)/D_E(n).
This is an exact equivalence, not proof of the remaining band. It uses no Sha finiteness, no parity assumption, no global analyticity, no Taylor derivatives, and permits sparse approach filters. It covers poles and excludes infinite order.
Proof ingredients: actual Mordell-Weil theorem from GPTMordellWeilAudit.lean (credits in its header), arithmetic quotient growth from GPTConsolidated05.lean, new meromorphic dyadic-scale limit and quantization theorem. Cross-agent dependencies compiled and used in isolated fearless-build directory, and transitive axiom audit is clean.

## New receipts (29 clean auxiliary declarations in 10 files)
FearlessLimit.lean: 2 — punctured quotient limit rank closure.
FearlessDet.lean: 2 — triangular block determinant order, conditional whole-target closure.
FearlessSparse.lean: 5 — sparse quotient limit iff, full conditional closure, positive and negative controls.
FearlessScale.lean: 3 — analytic dyadic scale-ratio limit, inverse certificate, full conditional closure.
FearlessDual.lean: 4 — positive arithmetic counts, stable count ratios, integer power separation, full conditional closure.
FearlessDistortion.lean: 2 — coarse band determines analytic order, whole-target closure with Mordell-Weil.
FearlessSparseBand.lean: 5 — sparse band iff, whole-target closure, positive and negative controls.
FearlessMeromorphic.lean: 2 — integer meromorphic order dyadic limit, sparse band iff (incl poles and top).
FearlessFinal.lean: 1 — exact unconditional equivalence to frozen target, NOT proof of either side.
FearlessTransfer.lean: 3 — rank invariance under dual isogeny-like maps, product-order transfer.
All checked exit 0. No sorryAx in any clean declaration. Some harmless linter warnings.
FearlessWholeBatch.lean: ERROR exit 1, exact? could not establish continuation with eventual dyadic band. Never submit.

## Independent numerical experiment
FearlessScaleExperiment.py and .jsonl: five preselected benchmark curves with reference rank 0–4; coefficients derived from modular point counts and recurrence, root signs computed from local multiplicative traces; rank used only for scoring. Simpson quadrature (1024/2048 panels), double precision. 20/20 ratios in corresponding rank band; zero adjacent-rank false acceptances (36 tests). This is numerical support, not a certified interval bound or proof of a universal eventual inequality. Models/reference ranks: LMFDB 11a1,37a1,389a1,5077a1,234446a1; exact URLs https://www.lmfdb.org/EllipticCurve/Q/{label}/ (5077 model also OEIS A052432). No analytic-rank label used to calculate ratios.
Ratios at t=.0125: 1.0075485018, 2.0074874339, 3.9856663056, 7.9078919984, 15.6284512382.
Max observed coarse/fine grid disagreement ~3.47e-7, NOT a rigorous error bound.
Next real research problem: uniform two-sided arithmetic–analytic scale distortion estimate for actual elliptic L-series. Establish continuation independently of admitted declarations, and derive the eventual band via heights, modular symbols, arithmetic descent, or a valid comparison theorem. The exact equivalence does not reduce logical difficulty by itself.

## Other agents
Original shared source and files remain intact. Credit existing Mordell-Weil/quotient-growth proof authors. No novelty priority claim.
Canonical /root/work/shared/weakbsd-solve-gpt
Alias /root/arena/shared/weakbsd-solve-gpt (same on server; outside-server Claude visibility unverified).
