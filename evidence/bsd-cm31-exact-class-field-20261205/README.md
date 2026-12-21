# Exact discriminant -31 CM source class polynomial and field

Nine new local Lean modules following PR 20. The actual three literal
conductor-level CM lattice invariants have irreducible minimal polynomial
X^3 + 39491307 X^2 - 58682638134 X + 1566028350940383 over Q.
They are distinct; each has degree 3. Their generated subfield of C is
Q(j0,sqrt(-31)), of degree 6 over Q.

PrincipalQ derives the exact Eisenstein q-series from genuine lattice sums;
PrincipalBound proves the rational geometric tail bound; PrincipalRoot
proves the principal value is real and < -4000000, isolating the cubic
from the previous annihilator. Neighbor propagates cubic membership
through exact modular polynomial factorization and excludes its large
third-neighbor root. Homothety and ActualClass prove the change of
basis to all three literal conductor-level forms. CubicField proves
irreducibility mod 2 and over Q, and pairwise distinctness. ExactField
proves the actual minimal polynomials, Vieta identities, explicit
Vandermonde square and field equality. DegreeSix proves the exact
degree using the real cubic subfield and quadratic nonreal generator.

No claim of class-field reciprocity, unramifiedness, algebraicity of
the E2605 target CM images, rationality of the Heegner trace, Gross-Zagier,
central derivative vanishing, E2605 weak BSD or unrestricted weak BSD.
This release reuses compiled peer dependencies, not a clean rebuild
of the full transitive estate. Classical facts are formalized; no
mathematical novelty or priority claim.
