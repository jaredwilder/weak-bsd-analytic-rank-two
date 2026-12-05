# Explicit integral CM source j-invariants

A sequel to PR 19. The true three conductor-level CM source j-values satisfy a common explicit monic polynomial Pcm in Z[X] of degree 13. Main endpoints BSDCM.actual_CM_integral, BSDCM.Pcm_degree, BSDCM.actual_annihilator.

CubicNorm proves the multiplication-matrix cubic norm identity over arbitrary commutative rings by exact linear combinations. CMAnnihilator applies it twice to the three true degree-two modular polynomial equations; integer polynomial reduction and the factorization of the resulting degree-40 expression are verified by Lean ring. IntegralCM removes repeated powers, proves monicity and degree, and obtains IsIntegral Z for each of the actual CM j-values. generate_elim.py produces the candidate elimination coefficients by exact sparse integer polynomial arithmetic; the Lean proof, not this script, establishes the identities.

This is a common annihilator, not a proof of the minimal Hilbert class polynomial or field of definition of the target E2605 image. CM reciprocity, arithmetic normalization/descent of the modular map, central derivative vanishing, E2605 and unrestricted weak BSD are still open. Fresh replay of the three new modules against compiled peer dependencies, not full transitive rebuild.
