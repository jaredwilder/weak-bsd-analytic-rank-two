import E137Descent
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! E137 Mordell-Weil finiteness WITHOUT the sorried library instance (/solve 2026-12-02, Claude Opus 5.5):
the CLEAN E137 2-descent (R2D137.δh, δh_ker, δh_img) + the peer GPT-6 native Northcott and uniform
parallelogram height laws for y^2 = x^3 - A x (A = 18769) + Mathlib's AddCommGroup.fg_of_descent'.
Removes the [Module.Finite] hypothesis from the E137 weak BSD close. -/

namespace R2D137
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_2quotient_finite :
    Finite (E137.Point ⧸ (zsmulAddGroupHom (α := E137.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2 × Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P, rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E137.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [← δh_ker]
  infer_instance

noncomputable def hE137 : E137.Point → ℝ := FullBSDHeight.shortNaiveHeight (18769 : ℚ)

theorem e137_Northcott : Northcott hE137 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (18769 : ℚ) B

theorem e137_height_nonneg : ∀ P : E137.Point, 0 ≤ hE137 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e137_height_parallelogram :
    ∃ C : ℝ, ∀ P Q : E137.Point, |hE137 (P + Q) + hE137 (P - Q) - 2 * (hE137 P + hE137 Q)| ≤ C :=
  FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram (18769 : ℚ) (by norm_num)

theorem E137_group_fg : AddGroup.FG E137.Point := by
  haveI : Finite (E137.Point ⧸ (zsmulAddGroupHom (α := E137.Point) 2).range) := actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α := E137.Point) 2).range =
      (zsmulAddGroupHom (α := E137.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α := E137.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C, hC⟩ := e137_height_parallelogram
  exact @AddCommGroup.fg_of_descent' E137.Point _ hE137 C hfin e137_height_nonneg hC e137_Northcott

/-- **E137 Mordell-Weil, no sorried instance.** -/
theorem E137_MordellWeil : Module.Finite ℤ E137.Point :=
  Module.Finite.iff_addGroup_fg.mpr E137_group_fg

end
end R2D137

#print axioms R2D137.actual_2quotient_finite
#print axioms R2D137.E137_group_fg
#print axioms R2D137.E137_MordellWeil
