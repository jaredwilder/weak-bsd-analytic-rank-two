# Absolute arithmetic Frobenius and actual E2605 local detection

## Result and scope

This closes the missing compatible absolute Galois lift flagged by the Dec 2 hard-wall handoff. It does NOT prove the analytic-to-Selmer implication, E2605 weak BSD, or universal weak BSD.

For an arbitrary Galois extension L/Q (possibly infinite), any prime P of the ring of integers over a nonzero rational prime admits an actual arithmetic Frobenius. Proof: every finite collection of integral-element Frobenius congruences lies in a finite Galois intermediate field, where the Mathlib Frobenius existence theorem applies; its automorphism extends to L. The constraints are closed in the compact Krull topology, and their finite intersection property gives one automorphism satisfying all of them simultaneously. No compatibility hypothesis. A prescribed unramified finite Frobenius lifts by lying-over, restriction and uniqueness. Applying the estate's order-six prime theorem beyond the discriminant gives actual absolute Frobenius elements at arbitrarily large rational primes with the prescribed restriction or its inverse.

For actual E2605, existing independent mod-3 rational Kummer classes and the genuine finite affine field give actual absolute arithmetic Frobenius elements. They lie in the decomposition subgroup at the selected prime, outside the quadratic subgroup for Q(sqrt(-71)), and their square is in that subgroup and the residual action kernel. The chosen scalar functional of the seed value is nonzero and of the other is zero. Inertness is proved by reducing sqrt(-71), whose Frobenius is its negative, and ruling out a square root in ZMod p. The actual cocycles cannot be proportional on the local decomposition group modulo an arbitrary coboundary: evaluate at the squared Frobenius, which acts trivially on the residual module. This is a genuine existential pair, not a theorem asserting arbitrary Heegner seeds are saturated, and not a proof of local Tate reciprocity.

## Modules

- AbsoluteFrob: finite restriction, actual Frobenius lift, congruence transport.
- AbsoluteCompact: compactness and all integral-element Frobenius congruences.
- AbsolutePrescribed: lift of a prescribed unramified finite Frobenius.
- AbsolutePrime: arbitrarily large rational primes, actual extended prime and stabilizer.
- AbsoluteResidue: actual quotient field algebraically closed, exact p-th and p-squared power identities.
- ResidueLocal: actual quotient characteristic and Frobenius on the localized ring.
- E2605AbsoluteDetection: actual E2605 two Kummer cocycles and compatible absolute Frobenius.
- E2605LocalNonspan: no local scalar/coboundary relation.
- E2605Inert: actual quadratic inertness criterion and outside-subgroup transport.
- E2605InertLocal: joins actual inert prime selection, decomposition, Kummer detection, and nonspan.

## Boundaries

The final result requires no extra mathematical assumptions beyond the concrete existing E2605 estate and standard Lean axioms. The universal theorem is NOT closed. In particular, actual Gross-Zagier identity, global Kolyvagin/Euler-system reciprocity and Selmer rank restriction, and arbitrary higher-rank comparison are not proved here. Nor does the selected prime theorem establish all auxiliary congruences (e.g. p = 11 mod 12), the full elliptic reduction group homomorphism, or its compatibility with global torsion and division points. Do not equate decomposition-group nonspan with a Selmer bound.

The replay uses existing compiled peer dependencies, not a clean rebuild of the entire estate. Credit: prior GPT/Claude arithmetic, finite prime selection and Kummer work, Mathlib finite/infinite Galois and Frobenius infrastructure; this round proves the new compatible absolute lift, actual residue and local detection chain.

FormalConjectures HEAD: 9097e2f90e66d2f6244209cb1c07f7120d17ec53. See REPLAY.full.log for actual build completion and all per-module logs for axiom audits.
