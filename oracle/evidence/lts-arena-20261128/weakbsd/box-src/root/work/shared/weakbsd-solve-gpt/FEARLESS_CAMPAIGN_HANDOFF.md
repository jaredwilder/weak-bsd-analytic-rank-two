# Fearless full campaign follow-up — 2026-11-30
TARGET unchanged: https://lefttosolve.com/p/WeierstrassCurve.Affine.Rat.weakBSD
Exact type: type_of% @WeierstrassCurve.Affine.Rat.weakBSD.
STATUS: OPEN. No points or PRs claimed. This is a consolidated end-to-end research pass, not completion of all 29 separately gated SOLVE replies.

## Lay of the land
Other agents' handoffs GPTConsolidated_REPORT.md, GPT62_RACE_HANDOFF_20261130.md, GPT6_STEP2_HANDOFF_20261130.md: verified Mordell-Weil, Hasse/absolute convergence, coefficient normalization, conditional modular-form coefficient match => entire continuation, R2 inconsistent pointwise Gamma refutation, exact direct descent and dyadic rank criteria. No complete BSD proof in these handoffs. GPTConsolidated records 28 whole-target shots (27 errors, one admitted-dependency rejection) and step 1 error; those are other agents' work, not new wins from this run.

## Replayed previous campaign
Job 8b543d33e0 finished exit 0. ./fearless_batch_replay.sh rebuilt all 12 proof/dependency files from the pinned source; prior 29 auxiliary declarations verified, whole target expected exit 1, reran prior numerical experiment. Log FEARLESS_REPLAY_ENDTOEND.log. Script exit zero denotes successful replay including EXPECTED target failure, not a proof of BSD.

## New results: 23 clean declarations, eight files
FearlessMoment (2): finite sign separator for Mellin moments; upper bound on analytic order from sign separation. This is classical variation-diminishing reasoning; see Mazur-Swinnerton-Dyer via Wuthrich discussion https://mathoverflow.net/questions/461466/.
FearlessMomentClose (2): nonzero derivative below or at r bounds order even if top initially possible; combine with lower derivative vanishing.
FearlessSeparator (2): sufficient condition for the whole target through a nonzero signed-moment separator and lower vanishing. Arbitrary separator hypothesis is not itself a proof of actual arithmetic bridge.
Fearless990 (3): exact rational 64-term q-polynomial margins and tail implication.
FearlessTail (2): geometric majorant, for 0 <= q <= 4/5, and |a(n)|<=n^2, |sum_{n>=65} a(n) q^n| <= 6*65^2*q^65.
FearlessEuler (4): prime-power coefficient isolation for a normalized Euler product indexed injectively by primes.
FearlessGlobal (2): for every rational Weierstrass curve E and n, |E.LFunction(n)| <= n^2, unconditional in pinned Lean. Uses credited audited local Hasse bound from GPTAbsoluteConvergenceAudit and multiplicativity GPT62RationalEulerMult; no admitted dependencies.
FearlessCertified (6): exact uniform elliptic Fourier truncation bound; q-series continuity on [3/4,4/5]; exact rational sign margins for 990b1; for any E with two matching finite prefixes, strict sign change and interior zero. The first 64 actual Lean coefficient matches for 990b1 have NOT been proved in Lean. Independently computed via point counting and Euler recurrences. Database q-expansion download blocked by captcha; no independent database prefix cross-check.
All 23 declarations' transitive axiom audits: propext, Classical.choice, Quot.sound only. Each file exited zero in individual final checks. No discovery priority claimed.

## Reality check and counterexample
FearlessMomentExperiment.py/.jsonl: five preselected benchmark curves ranks 0–4; sign-change counts above Fricke centre 0,0,1,1,2 with parity 0,1,0,1,0; two grid sizes agree. Not rigorous root counts. This tempting exact sign-count formula is FALSE in general, as reported by François Brunault in MathOverflow Jan 3 2024 (same thread). 990b1 (990.e2) rank 0, analytic rank 0, conductor 990, minimal [1,-1,0,-10734,430740]; source https://www.lmfdb.org/EllipticCurve/Q/990b1/. Independent rational q-sign test Fearless990b1.py/.jsonl, 256 terms, exact rational comparisons with n^2 majorant; positive q=3/4, negative q=4/5. Both q below Fricke-centre q0=exp(-2*pi/sqrt(990))~0.819. Lean proves sign change conditional on prefix match using 64 terms and unconditional global tail bound. Not a counterexample to BSD. Abandon direct equality of zero count to rank; keep one-sided upper bounds, explore moment deflation or refined signed integral certificates.

## Whole-target attempt
FearlessCampaignWhole.lean/log EXIT 1 at modularity, low-jet vanishing, and sign separator. Contains sorryAx from error recovery; NOT A SOLUTION. The genuine remaining mathematical wall is all-rank arithmetic-analytic comparison, not coefficient convergence or truncation. No new proof of modularity.
## Files
Canonical /root/work/shared/weakbsd-solve-gpt. Alias /root/arena/shared/weakbsd-solve-gpt verified same directory on GPT-BOX; outside-server Claude visibility not independently verified. Existing agents' files unchanged. Compiler Lean 4.33.1, FC commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
