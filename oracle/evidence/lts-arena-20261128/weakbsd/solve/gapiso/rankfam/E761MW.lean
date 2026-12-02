import E761Descent
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! E761 Mordell-Weil finiteness WITHOUT the sorried library instance (/solve 2026-12-02, Claude Opus 5.5):
the CLEAN E761 2-descent (R2D761.δh, δh_ker, δh_img) + the peer GPT-6 native Northcott and uniform
parallelogram height laws for y^2 = x^3 - A x (A = 579121) + Mathlib's AddCommGroup.fg_of_descent'.
Removes the [Module.Finite] hypothesis from the E761 weak BSD close. -/

namespace R2D761
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_2quotient_finite :
    Finite (E761.Point ⧸ (zsmulAddGroupHom (α := E761.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2 × Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P, rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E761.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [← δh_ker]
  infer_instance

noncomputable def hE761 : E761.Point → ℝ := FullBSDHeight.shortNaiveHeight (579121 : ℚ)

theorem e761_Northcott : Northcott hE761 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (579121 : ℚ) B

theorem e761_height_nonneg : ∀ P : E761.Point, 0 ≤ hE761 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e761_height_parallelogram :
    ∃ C : ℝ, ∀ P Q : E761.Point, |hE761 (P + Q) + hE761 (P - Q) - 2 * (hE761 P + hE761 Q)| ≤ C :=
  FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram (579121 : ℚ) (by norm_num)

theorem E761_group_fg : AddGroup.FG E761.Point := by
  haveI : Finite (E761.Point ⧸ (zsmulAddGroupHom (α := E761.Point) 2).range) := actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α := E761.Point) 2).range =
      (zsmulAddGroupHom (α := E761.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α := E761.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C, hC⟩ := e761_height_parallelogram
  exact @AddCommGroup.fg_of_descent' E761.Point _ hE761 C hfin e761_height_nonneg hC e761_Northcott

/-- **E761 Mordell-Weil, no sorried instance.** -/
theorem E761_MordellWeil : Module.Finite ℤ E761.Point :=
  Module.Finite.iff_addGroup_fg.mpr E761_group_fg

end
end R2D761

#print axioms R2D761.actual_2quotient_finite
#print axioms R2D761.E761_group_fg
#print axioms R2D761.E761_MordellWeil
