# Explicit eta-coordinate arithmetic descent of the E32 primitive

13 kernel-checked modules. A single nonzero normalization `a` works globally.
`BSDArith.algebraic_primitive` is a genuine lift of the point
`point 1 (by decide) (a * BSDTwist.G z)` to the curve over the relative
algebraic closure of Q in C, provided the actual lattice j-value is algebraic.
`BSDArith.actual_CM_primitive` discharges that hypothesis at all three literal
unshifted conductor-level CM inputs after multiplying the parameter by four.

Proof chain: Ramanujan E4 derivative; lattice-to-Eisenstein identities;
exact level-two discriminant quotient h; j and j(2z) rational formulas in h;
differential identity for B=E2(z)-2E2(2z) including exceptional cases;
eta-derived Xr,Yc on y²=x³-x; analytic differential system uniqueness;
global meromorphic continuation and exclusion of lattice poles;
two-torsion translation; algebraic group lift.

Credit: q-series helper proofs in Ramanujan adapt private lemmas from pinned
Mathlib NumberTheory/ModularForms/QExpansion.lean. Uses Claude's genuine
g2, eta_add_nat and translation formulas in FrozenR2Fam; prior shared
uniformization, addition, CM algebraicity, and actual primitive theorems.
No priority claim.

Scope: this is the low-level primitive and the three unshifted inputs, NOT
the full character-twisted sum at the rational translates, NOT algebraic
descent of the whole E2605 Heegner trace, NOT reciprocity, NOT central
derivative vanishing, NOT E2605 or unrestricted weak BSD.
