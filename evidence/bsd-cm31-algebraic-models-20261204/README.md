# CM31 algebraic source models, 2026-12-04
Main endpoints BSDCM.all_actual_CM_j_algebraic and BSDCM.actual_algebraic_model.
This release attacks the arithmetic source of the E2605 Heegner map following PR 18.

- IndexTwo: exact even/odd coset decomposition of a genuine complex lattice; summable Eisenstein series split under index two.
- Invariants: true g2,g3 transformation formulas from the elliptic ODE and half-period derivative.
- CMPeriod: exact norm-eight endomorphism of the discriminant -31 lattice.
- Discriminant: arbitrary period-pair Weierstrass P surjectivity (Liouville), no double root (elliptic ODE uniqueness), and nonzero discriminant.
- Modular2: proves the classical degree-two modular polynomial on actual lattice invariants; no modular polynomial premise.
- Algebraicity: any triangle of complex j-values satisfying Phi2 is algebraic over Q. A transcendental value would embed Q[X]; specializing the integral closure at X=0 forces both neighbors to 54000, contradicting Phi2(54000,54000) != 0.
- ActualCM: explicit norm-eight matrices on all three literal conductor-level Heegner lattices (not just reduced representatives). Three index-two steps return to the same j-value, yielding algebraicity.
- AlgebraicModel: each actual lattice has a nonzero complex rescaling giving algebraic g2,g3 with nonzero discriminant.

The result uses exact algebra, no numerical estimates, no CM reciprocity theorem, and no BSD or Gross-Zagier hypothesis. This is algebraicity of the source elliptic curves, not algebraicity of the images of their CM points under the E2605 map. Rational normalization/descent of the map, class-field reciprocity, arithmetic heights and exact central derivative vanishing remain open. No unrestricted weak BSD proof.

Build uses prior GPT and shared peer mathematics for Weierstrass ODE, addition, CM forms and real cusp map. Selected dependency binaries pinned; does not claim a clean full transitive rebuild.
