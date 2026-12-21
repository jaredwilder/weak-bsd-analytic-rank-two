# Native quadratic base-change L-function product for E2605 over K31

Main endpoints (no extra mathematical premises):
- BSDExcept.every_prime_native: exhaustive native place fibres and polynomial identities at every rational prime.
- BSDExcept.native_global_LFunction: equality of the actual Mathlib arithmetic functions EK.LFunction = E.LFunction * Et.LFunction (Dirichlet convolution).
- BSDExcept.native_global_LSeries: equality EK.LSeries s = E.LSeries s * Et.LSeries s on Re(s)>3/2.

Here E is E2605, Et is E80755, and EK is the actual base change to Q(sqrt(-31)).
BSDExcept.native_global_continuation transports the two rational analytic continuations to the product over K31; both continuation hypotheses are explicit.

All five exceptions from PR15 are discharged. At 2,5,521 the split places are proved and the native factors are 1 via the actual normalized valuations and the CM c4^3=1728 Delta identity. At 31 the unique ramified place has norm 31, and the rational twist has additive reduction. At 3 the minimal-model transport is repaired without assuming 3 is a unit; the inert polynomial is 1+6X+9X^2. The global assembly uses finite prime-power fibres of the actual infinite Euler product, norm support and multiplicativity, not a surrogate coefficient table. The complex product uses absolute convergence from Claude's GapDConv1 and Mathlib convolution.

Credit: earlier GPT and Claude local arithmetic, CountJoin minimal-model work, GapDConv1 convergence, Mathlib. These are formal proofs of classical identities, not claims of new mathematical identities or priority. This release reuses compiled peer dependencies, not a recursive clean rebuild. It does not prove either E2605 weak BSD or unrestricted weak BSD. Gross-Zagier, global Kolyvagin descent, and the rank comparison remain open.

## Genuine continuation and final rank gate
`TrueContinuation.lean` applies the actual rational continuation and nonzero
twist certificate from AuxProductActual. No continuation assumptions remain
in `BSDExcept.true_native_product_gate`.
`TrueRankGate.lean` joins the prior rank >=3 theorem and the exact first-moment
equivalence: there is an actual analytic continuation L of EK with L(1)=0
and deriv L 1=0 iff WeakBSD(E2605). This is not a proof of that vanishing.
The combined theorem uses the classical decidable-equality instance for
the rank comparison. It does not import an unproved rank-one theorem.
