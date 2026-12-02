# GPT-6 kernel CM coefficient support strike — 2026-12-01

**Full weak BSD target remains OPEN.** This isolated work proves actual E2605 LFunction support and zero coefficients via exact elliptic CM trace arithmetic, and uses the independent GPT signed sparse bridge for the original 617 numerical grid. It does NOT prove all E2605 617 finite signed inequalities, let alone all rational elliptic BSD. No PR or LeftToSolve score claim.

## New kernel endpoints

- `E2605FourSupport.lean`: proof from actual `hc n` (sum over Gaussian norm x²+y²=n with x odd and y even) that `hc n=0` for `n%4≠1`. Exact integer modular square arithmetic; theorem `squarefree_congruent_family_support_mod_four` generalizes to every squarefree congruent twist d≡1 mod4, 3∤d. `E2605_LFunction_support_one_mod_four` gives the actual E2605 LFunction identity; `E2605_selected_lowerTerm_reduce_to_mod_four` and upper counterpart remove 75% of each 100k actual elliptic Fourier summation, no numerical approximation.
- `E2605BadPrimeSupport.lean`: using Jacobi symbol multiplicativity, proves `(W 2605).LFunction n=0` whenever `5|n` or `521|n` for n>0. `allowableExponent n := n%4=1 ∧ ¬5|n ∧ ¬521|n`. Lower and upper original finite sums are EXACTLY their restriction to allowable exponents.
- `E2605SignedSupport.lean`: imports collaborator `GPT6SignedBridge.signed_lowerSum_as_two_nonnegative_polynomials`, yielding `actual_E2605_original_grid_signed_sparse_support` for every original panel `i`, with exactly the original `selected 100000` and original E2605 elliptic coefficient `a`. This is ready for coefficient-gap encoding and Horner receipts in sibling `GPT6_SIGNED_GRID_BRIDGE_20261201_1500`.
- `SupportRelease.lean`: aggregate full axiom audit: `[propext, Classical.choice, Quot.sound]`, no `sorryAx`, no numerical-data oracle.

## Verified arithmetic magnitude

Of the original positive integers 1...100000, exactly **19962** satisfy the allowable support test; **80038** are mathematically forced zero by the already kernel-checked support theorems (80.038% of index entries). The **19962 count was independently evaluated in Python integer arithmetic**, not yet itself certified as a cardinal equality in Lean. The support zero-theorems and finite-sum equalities are fully kernel proved regardless of that counting receipt.

The independent previous PARI/GP check matched 100,000 coefficients, and its sparse list has 9033 nonzero coefficients; those facts are external corroboration, not part of this Lean support proof. The 19,962 allowable indices still include the other zero coefficients.

## Next concrete closure

Use `allowableExponent` to reduce any coefficient list certificate to the 19,962 candidate positions, and `GPT6SignedBridge.finite_signed_euler_lower_from_sparse_integer_receipts` to validate all 617 original `p/n` records. The other lane `gpt6-close-r2-20261201` has already kernel checked all 618 actual exp+log endpoints and all grid geometry; separate `GPT6_REAL_PANELS_20261201_1505` is assembling the 617 global log-panel theorem. Even a completed E2605 third moment only supplies E2605 BSD if GZK rank-one implication is formalized; unrestricted BSD remains open.

`REPLAY.sh` rebuilds every production module and checks no `sorryAx`; source/log integrity is recorded in `SHA256SUMS`.
