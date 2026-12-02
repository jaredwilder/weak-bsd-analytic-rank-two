import E257Descent
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! E257 Mordell-Weil finiteness WITHOUT the sorried library instance (/solve 2026-12-02, Claude Opus 5.5):
the CLEAN E257 2-descent (R2D257.δh, δh_ker, δh_img) + the peer GPT-6 native Northcott and uniform
parallelogram height laws for y^2 = x^3 - A x (A = 66049) + Mathlib's AddCommGroup.fg_of_descent'.
Removes the [Module.Finite] hypothesis from the E257 weak BSD close. -/

namespace R2D257
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_2quotient_finite :
    Finite (E257.Point ⧸ (zsmulAddGroupHom (α := E257.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2 × Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P, rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E257.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [← δh_ker]
  infer_instance

noncomputable def hE257 : E257.Point → ℝ := FullBSDHeight.shortNaiveHeight (66049 : ℚ)

theorem e257_Northcott : Northcott hE257 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (66049 : ℚ) B

theorem e257_height_nonneg : ∀ P : E257.Point, 0 ≤ hE257 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e257_height_parallelogram :
    ∃ C : ℝ, ∀ P Q : E257.Point, |hE257 (P + Q) + hE257 (P - Q) - 2 * (hE257 P + hE257 Q)| ≤ C :=
  FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram (66049 : ℚ) (by norm_num)

theorem E257_group_fg : AddGroup.FG E257.Point := by
  haveI : Finite (E257.Point ⧸ (zsmulAddGroupHom (α := E257.Point) 2).range) := actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α := E257.Point) 2).range =
      (zsmulAddGroupHom (α := E257.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α := E257.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C, hC⟩ := e257_height_parallelogram
  exact @AddCommGroup.fg_of_descent' E257.Point _ hE257 C hfin e257_height_nonneg hC e257_Northcott

/-- **E257 Mordell-Weil, no sorried instance.** -/
theorem E257_MordellWeil : Module.Finite ℤ E257.Point :=
  Module.Finite.iff_addGroup_fg.mpr E257_group_fg

end
end R2D257

#print axioms R2D257.actual_2quotient_finite
#print axioms R2D257.E257_group_fg
#print axioms R2D257.E257_MordellWeil
