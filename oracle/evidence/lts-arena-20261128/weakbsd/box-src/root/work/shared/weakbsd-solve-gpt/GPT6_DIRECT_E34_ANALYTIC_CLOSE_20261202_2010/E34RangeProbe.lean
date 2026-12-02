import E34ProofPrefix
import Mathlib
namespace R2D
open WeierstrassCurve WeierstrassCurve.Affine
#check δh
#check δh.range
#check AddMonoidHom.range
#check @AddMonoidHom.range
#check @QuotientAddGroup.quotientKerEquivRange
#check @AddCommGroup.fg_of_descent'
example : AddSubgroup (Q2 × Q2) := δh.range
example : Finite (E34.Point ⧸ (zsmulAddGroupHom (α:=E34.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2×Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P,rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E34.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm
  rw [←δh_ker]
  infer_instance
end R2D
