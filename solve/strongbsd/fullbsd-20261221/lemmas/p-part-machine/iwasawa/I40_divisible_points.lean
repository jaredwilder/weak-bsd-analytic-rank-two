-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Fiber
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Basic

open TauCeti.Isogeny WeierstrassCurve.Affine

variable {F : Type*} [Field F] [DecidableEq F] [IsSepClosed F] (W : WeierstrassCurve.Affine F)
  [W.IsElliptic]

/-- E(F) is n-divisible over a separably closed field in which n is invertible: [n] is a separable
isogeny, and a separable isogeny is surjective on points. This is the section s of the Kummer sequence. -/
theorem points_divisible {n : ℤ} (hn : (n : F) ≠ 0) (Q : W.Point) : ∃ P : W.Point, n • P = Q := by
  have hψ := psiFunctionField_ne_zero W hn
  haveI := (isSeparable_mulByIntIsogeny_iff W hψ).2 hn
  obtain ⟨P, hP⟩ := (mulByIntIsogeny W hψ).toPointHom_surjective Q
  refine ⟨P, ?_⟩
  rw [← hP, ← Hom.pointMap_ofIsogeny_eq_toPointHom, ofIsogeny_mulByIntIsogeny, Hom.zsmul_pointMap,
    Hom.id_pointMap]

#print axioms points_divisible
