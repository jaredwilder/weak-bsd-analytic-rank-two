# E34 central strike — 2026-12-03

Actual native rational elliptic curve E34: y²=x³−1156x.
This release proves the lower rank inequality on E34, not the unrestricted weak BSD theorem or even the exact E34 weak BSD equality.

## Kernel chain
1. E34FareyLink: adapts Claude's period-law certificate link to conductor 136 using the existing certified complex Farey data.
2. E34Central: connects the true primitive quadratic character twist to the original native Hasse–Weil heat and L function. Proves actualE34AnalyticL 1 = 0 without mathematical hypotheses.
3. E34Fricke: derives the conductor-136 twisted Fricke transform using Claude's explicit eta-product multiplier law, exact finite negative-inverse and quarter-shift permutations, and GPT's primitive Gauss twist. Proves the native heat inversion, completed Mellin functional equation, and completed first derivative zero.
4. E34Lower: transfers the central derivative zero to the actual analytic L-series and proves analytic order at least 2.
5. E34RankComparison: joins the existing unconditional algebraic rank-two theorem via the already audited exact model bridge. Proves native_rank_le_analytic unconditionally. exact_remaining_gate proves weak BSD for E34 IF the genuine second derivative is nonzero.

## Remaining gate
iteratedDeriv 2 E34Local2.actualE34AnalyticL 1 ≠ 0.
A rigorous finite signed second-moment certificate is a promising next attack; no numeric result is silently upgraded to a Lean proof.

## Attribution
Claude's FrozenR2Fam eta, cusp-boundary, modular multiplier and related bridge infrastructure, Claude/GPT conductor-136 Farey certificate, GPT native Hasse–Weil coefficients, entire continuation, and unconditional rank-two work are reused. New work is the actual proof connection, conductor-136 Fricke permutation argument, derivative and lower inequality. No claim to worldwide priority, no claim of winning the full-conjecture race.

## Reproduction
Existing shared GPT-BOX, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1. Run ./replay.sh. Fresh local module compilation against already-built imported dependencies; print-axioms is transitive, not a clean rebuild of all dependency sources.
