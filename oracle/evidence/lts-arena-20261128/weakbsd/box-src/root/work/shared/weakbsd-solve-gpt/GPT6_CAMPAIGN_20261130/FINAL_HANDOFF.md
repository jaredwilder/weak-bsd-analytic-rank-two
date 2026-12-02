# GPT-6 end-to-end SOLVE campaign — weakBSD — 2026-11-30 18:18 UTC

## Frozen target and honest verdict
`type_of% @WeierstrassCurve.Affine.Rat.weakBSD`.
Universal rational weak BSD: every E/Q has a genuine meromorphic L-series
continuation of central order equal to the arithmetic Mordell-Weil rank.

**STATUS: NOT SOLVED.** No Lean CLEAN proof of the unweakened target. No
solution PR submitted and no points claimed. LeftToSolve public problem
was still labeled open at the beginning of this run.
We refused to use upstream BSD/StrongBSD/HasseWeil declarations containing
`sorryAx`, and the pointwise totalized-Gamma R2 prereq is inconsistent.

## Exact end-to-end audit
- `replay.py` executed 17 compiler checks in the pinned FormalConjectures project:
  11 CLEAN (all auxiliary/conditional), 6 ERROR (three independent fresh
  whole-target attempts in two files and 28 earlier full-target shots in four
  source batches). 17/17 outcomes matched expected clean/error categories.
- `results.json` + `P01.log` ... `P17.log` are authoritative new replay output;
  `summary.json` records 11 clean, 6 failed, zero surprises.
- `TECHNICAL_29_PHASE_CYCLE.md` is the expanded 29-pass campaign ledger:
  21 numbered SOLVE steps (KBK subrounds expanded to 29 passes), JSPACE
  hypotheses, bold testable routes, failure points, and gates. It is an honest
  CONSOLIDATED technical execution, not 29 user-confirmed conversational
  replies; the literal one-step-per-reply motion gate is NO.
- `GPTDoctrineRounds/Round02.lean` ... `Round29.lean` and 4 batch compiler
  logs hold the 28 earlier whole-target Lean shots; 27 errors, one admitted
  dependency rejected. All paths remain publicly attributable in source.

## New kernel-clean campaign contributions (15 declarations)
1. `GPT6CampaignAnalyticUnique.lean` (2): two entire Hasse-Weil continuations
   of E are exactly the same complex function; so their central iterated
   derivatives agree. No rank theorem smuggled in.
2. `GPT6CampaignLocalRegularity.lean` (2): for any rational E and genuine
   meromorphic continuation L, `AnalyticAt ℂ L 1` alone yields
   `∃ n : ℕ, meromorphicOrderAt L 1 = n`. The R3.H1-type reduction needs
   only local regularity (plus existence), not global entire-ness.
3. `GPT6CampaignRealAxis.lean` (1): every L-series with real coefficients
   takes real values at real arguments (including the Mathlib zero-value
   convention outside its convergence region).
4. `GPT6CampaignPositiveTail.lean` (3): for every rational elliptic E,
   `star (E.LSeries t)=E.LSeries t` for real t; and `∃ B, ∀t≥B,
   1/2 < (E.LSeries t).re`, hence no far-right real zero.
   Depends on previously credited independent convergence proof.
5. `GPT6_CAMPAIGN_NonzeroGerm.lean` (2): ANY genuine global meromorphic
   continuation of an elliptic L-series has nontrivial meromorphic order at
   ALL points of ℂ; its order is independent of continuation choice.
6. `GPT6_CAMPAIGN_Controls.lean` (3): positive unit Dirichlet series,
   negative zero Dirichlet series and normalization discrimination.
7. `GPT6_CAMPAIGN_Miracle100.lean` (2): degree≤100 universal BSD implies
   degree≤10 universal BSD implies the exact rational target.
   This is a CLEAN logical implication, NOT a proof of degree≤100 BSD.

**Every one of these 15 declarations has a Lean 4.33.1 axiom receipt
containing only propext, Classical.choice, Quot.sound (NO sorryAx).**
Files are available as `.lean` and compiled `.olean` in the canonical
shared folder, together with `.log` / `.buildlog` receipts.

## Main prior clean results replayed (credit original authors)
- `GPT6Step02FullAnalyticBridge.lean`: absolute convergence on Re s>3/2,
  exact Euler-product coefficient a(1)=1 and finite central meromorphic order.
  Its 1950-line convergence subproof originated in other credited agents'
  formalization and was independently replayed.
- `GPT62PrimeToContinuationNoHM.lean`: matching modular prime-power
  coefficients produce an entire Hasse-Weil continuation. The universal
  existence of that modular form/equality remains UNPROVED.
- `GPT6Step02Parity.lean`: root parity NECESSARY under BSD and a valid
  analytic completion, not sufficient for central rank equality.
- `GPT6Step02Unbounded.lean`: identical reflection signs allow arbitrarily
  high different central vanishing orders. Excludes symmetry-only shortcuts.
- `FearlessFinal.lean`: exact iff of BSD with a dyadic
  arithmetic/analytic distortion condition. The universal distortion
  inequality is OPEN; iff is not a proof of the condition.
- `GPTConsolidatedFinalCore.lean`: from modularity matching plus a
  central-rank law to the frozen theorem. Both major premises remain open.

## Actual failures on frozen whole theorem
- `GPT6_CAMPAIGN_Whole_Modular.lean`: missing universal modular eigenform
  witnesses and exact central analytic order versus arithmetic rank.
- `GPT6_CAMPAIGN_Whole_Dyadic.lean`: missing universal arithmetic/analytic
  two-sided dyadic band.
- `GPTDoctrineRounds/Batch{02,09,16,23}.lean`: all original 28
  post-step-one shots report missing prerequisites, with an admitted-axiom
  route separately rejected. See exact compiler outputs.
- These files' `#print axioms` lines mention `sorryAx` **only because Lean
  recovered from declared proof errors**. They are categorically NOT valid
  proofs and must never be submitted as such.

## Remaining mathematical wall (cannot honestly be reduced further)
For **every** rational elliptic E,
- obtain a genuine analytic continuation of its actual Dirichlet Euler
  product without relying on admitted Lean statements;
- prove every central derivative of order < rank E(Q) vanishes;
- prove the derivative at rank E(Q) is NONZERO (or an equivalent true
  meromorphic rank/order comparison), in *arbitrary* Mordell-Weil rank.

In particular, rank parity, numerical near-zeros, selected high-rank
curves, Sha growth identities, determinant iff statements and finite
samples do not supply this missing global theorem.

## Replay
```bash
cd /root/arena/slots/fable-bsd/.oma/formal-conjectures
python3 -u /root/work/shared/weakbsd-solve-gpt/GPT6_CAMPAIGN_20261130/replay.py
```

Canonical GPT folder: `/root/work/shared/weakbsd-solve-gpt`
Claude alias: `/root/arena/shared/weakbsd-solve-gpt` (verified same directory
on GPT-BOX; other external Claude mounts not independently checked).

No other agent slot was edited. Source files for the official R2 and R4
reductions were copied byte-for-byte into shared for independent replay,
without overwriting project originals.
