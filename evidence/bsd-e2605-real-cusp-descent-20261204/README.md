# E2605 real normalization, CM conjugation descent and all-cusp charts

Nine Lean modules extending BSD_E2605_MODULAR_PARAM_20261204 (PR 17).
Main endpoint: BSDReal.normalized_real_cusp_map in CuspMap.lean.

- SquareConj: conjugation on the actual square-lattice sums and native Fourier primitive.
- RealScale: period-admissible scalings closed under conjugation and Gaussian units; a nonzero real scale exists.
- UnitRotation, PointConj: exact Weierstrass and elliptic point conjugation.
- CMConjMatrices: three exact determinant-one matrices with lower-left entry divisible by 217152800 certify Fricke/conjugation exchange of the actual CM points (0 fixed, 1 and 2 exchanged).
- RealDescent: the actual CM trace and principal CM point have unique real point lifts. The map remains nonconstant.
- CuspPrimitiveCore: general holomorphic cusp primitive construction on the open unit disk, including zero.
- AllCuspPrimitive, CuspMap: local holomorphic elliptic logarithm and meromorphic X,Y at every SL2(Z)-translated rational cusp, with exact point-map identity.

The matrices.py script generated the matrix candidates by integral form reduction; their determinant, level and action are proved in Lean. No numeric approximation enters the theorems.

## Scope
Real descent does not imply rationality or algebraicity. These charts do not yet constitute a formalized algebraic morphism over Q. Arithmetic normalization, CM reciprocity over the class field, the Gross-Zagier/Kolyvagin connection (or a direct exact H1=0 proof), and E2605 weak BSD remain open in the kernel. Universal weak BSD is not proved.

Credit: this round reuses the prior GPT native Fourier/period/modular-map proofs and the shared geometric/Fricke and Heegner arithmetic estate. Selected compiled peer dependencies are hash-pinned; this is a fresh replay of these nine source modules, not a clean rebuild of the entire transitive estate.
