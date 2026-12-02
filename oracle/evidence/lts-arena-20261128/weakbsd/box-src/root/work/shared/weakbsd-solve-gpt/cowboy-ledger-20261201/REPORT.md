# COWBOY BSD research memory — 2026-12-01 UTC
## Frozen goal
`type_of% @WeierstrassCurve.Affine.Rat.weakBSD` in the pinned Formal Conjectures repo.
Never weaken the target, assume the desired rank equality, use admitted upstream BSD, or count a theorem with sorryAx as a proof. A successful conditional theorem is not a successful universal proof.
Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6); FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

## Durable prior knowledge
- SUMMARY.json / FILES.jsonl / DECLARATIONS.jsonl / RECEIPTS.jsonl / CLEAN_NAME_INDEX.json: searchable frozen snapshot of the enumerated research directories. Use the content-addressed objects/ store to recover original bytes by hash. Names and declaration occurrences are not unique theorem identities. Clean axioms do not discharge explicit hypotheses.
- GPT consolidated campaigns: finite generation and dyadic rank of the free part; actual local/global Euler factors and recurrence; absolute convergence Re(s)>3/2; Euler inverse and log derivative; higher prime powers holomorphic near s=1; log residue equals order; prime-square closure conditional on actual arithmetic residue. See campaign3-residue-inverse/REPORT.md and previous handoffs in the original shared directory.
- Claude: E32 and C36 unconditional instances independently replayed in the previous priority audit; C36 isogeny representatives and E9 clean logged proofs; E9 has not been separately replayed in this campaign. E5 rank-one arithmetic independent replay now completed (E5ArithmeticReplay.log and .exit).
- Historical false/insufficient routes: wrong q-expansion width formalization of modularity; pointwise totalized Gamma reflection; finite-grid sign sampling as proof; naive rank-dependent deflation positivity (counterexample controls preserved). Do not treat raw prime series outside its proven convergence region as a meromorphic continuation.

## New kernel-clean bridge
Build in order: SymSquare, SymEuler, ZetaHalf, SquareSplit, ZetaPrime, PrimeOnlyClose, GoodCofinite, TateActual. All have .olean files and final clean axiom receipts. 45 audited declarations (including supporting and adapted lemmas); no custom axiom or sorryAx in these declarations.
- SymSquare: cubic recurrence for squares of actual prime-power coefficients; local symmetric-square trace a_p^2-b_p; exact Mangoldt square split.
- SymEuler: global_rankin_selberg: E.LFunction.pmul E.LFunction = Numer E * Sym E, with explicit Euler products of local factors, including bad reduction. This is a formal coefficient identity, NOT analytic continuation/nonvanishing.
- ZetaHalf/ZetaPrime: zeta pole gives half residue after variable 2s-1, with nonprime powers removed rigorously.
- SquareSplit: absolutely convergent SymPrimePart and TatePrimePart for Re(s)>1; SquarePart=SymPrimePart-TatePrimePart.
- GoodCofinite: good reduction outside finite set for arbitrary rational elliptic E (minimal comparison adapted from Claude).
- TateActual: tate_prime_eq_zeta_sub with finite BadCorrection; actual_tate_half_residue unconditional.
- PrimeOnlyClose: continued_prime_agrees on Re(s)>3/2; continued_prime_residue; weakBSD_iff_prime_only and full_from_prime_only are conditional. ContinuedPrime is constructed using an actual meromorphic continuation L, not a new independent continuation.

## Shot04 exact residual goals
1. For arbitrary rational elliptic E, existence of L satisfying HasseWeil.HasMeromorphicContinuation E L. Correct classical modularity bridge remains to formalize.
2. Tendsto (fun t : R => ((t:C)-1)*SymPrimePart E t) from right at 1 to 0. Need genuine symmetric-square analytic/nonvanishing or an independent estimate; coefficient identity alone does not give it.
3. Tendsto (fun t : R => ((t:C)-1)*ContinuedPrime E L (SymPrimePart E) (TatePrimePart E) t) from right at 1 to 1/2 - finrank_Z(E.Point). This is the substantive arithmetic-analytic bridge. Do not assume it.
Tate residue is no longer an open goal on this route. Shot01 had four explicit goals; Shot04 has three.
All four exact-target shots exit 1. No universal BSD result accepted. No PR or points claimed.

## Next mathematical attacks
A. Establish symmetric-square log derivative via actual global Euler product and summability; identify higher-power terms as bounded near 2; connect to nonvanishing at 2 via genuine Rankin-Selberg/automorphic theorem. Check additive bad-prime local factors against the genuine symmetric-square L-function; finite corrections must be justified.
B. Correct modularity formalization, with width-one q expansion, and genuine analytic continuation of the actual L-series. Use existing recurrence/prime-power match.
C. Attack rank bridge independently using descent/height arithmetic and explicit formula; avoid circular equivalents. Investigate arithmetic structure of rank-one proof to identify transferable sublemmas.
D. E5 analytic integration: coordinate with ongoing Claude e5close work. Verify full theorem when actual clean receipt exists.
