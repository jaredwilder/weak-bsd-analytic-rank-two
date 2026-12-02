import E34ProofPrefix
import Mathlib
noncomputable section
namespace R2D
open WeierstrassCurve WeierstrassCurve.Affine
theorem actual_2quotient_finite :
  Finite (E34.Point ⧸ (zsmulAddGroupHom (α:=E34.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2×Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P,rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E34.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [←δh_ker]
  infer_instance
end R2D
#print axioms R2D.actual_2quotient_finite
end
