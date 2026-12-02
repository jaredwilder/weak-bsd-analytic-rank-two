import E313Descent
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! E313 Mordell-Weil finiteness WITHOUT the sorried library instance (/solve 2026-12-02, Claude Opus 5.5):
the CLEAN E313 2-descent (R2D313.δh, δh_ker, δh_img) + the peer GPT-6 native Northcott and uniform
parallelogram height laws for y^2 = x^3 - A x (A = 97969) + Mathlib's AddCommGroup.fg_of_descent'.
Removes the [Module.Finite] hypothesis from the E313 weak BSD close. -/

namespace R2D313
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_2quotient_finite :
    Finite (E313.Point ⧸ (zsmulAddGroupHom (α := E313.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2 × Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P, rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E313.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [← δh_ker]
  infer_instance

noncomputable def hE313 : E313.Point → ℝ := FullBSDHeight.shortNaiveHeight (97969 : ℚ)

theorem e313_Northcott : Northcott hE313 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (97969 : ℚ) B

theorem e313_height_nonneg : ∀ P : E313.Point, 0 ≤ hE313 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e313_height_parallelogram :
    ∃ C : ℝ, ∀ P Q : E313.Point, |hE313 (P + Q) + hE313 (P - Q) - 2 * (hE313 P + hE313 Q)| ≤ C :=
  FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram (97969 : ℚ) (by norm_num)

theorem E313_group_fg : AddGroup.FG E313.Point := by
  haveI : Finite (E313.Point ⧸ (zsmulAddGroupHom (α := E313.Point) 2).range) := actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α := E313.Point) 2).range =
      (zsmulAddGroupHom (α := E313.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α := E313.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C, hC⟩ := e313_height_parallelogram
  exact @AddCommGroup.fg_of_descent' E313.Point _ hE313 C hfin e313_height_nonneg hC e313_Northcott

/-- **E313 Mordell-Weil, no sorried instance.** -/
theorem E313_MordellWeil : Module.Finite ℤ E313.Point :=
  Module.Finite.iff_addGroup_fg.mpr E313_group_fg

end
end R2D313

#print axioms R2D313.actual_2quotient_finite
#print axioms R2D313.E313_group_fg
#print axioms R2D313.E313_MordellWeil
