import E41Descent
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
import Mathlib.RingTheory.Finiteness.Defs

/-! E41 Mordell-Weil finiteness WITHOUT the sorried library instance (/solve 2026-12-02, Claude Opus 5.5):
the CLEAN E41 2-descent (R2D41.δh, δh_ker, δh_img) + the peer GPT-6 native Northcott and uniform
parallelogram height laws for y^2 = x^3 - A x (A = 1681) + Mathlib's AddCommGroup.fg_of_descent'.
Removes the [Module.Finite] hypothesis from the E41 weak BSD close. -/

namespace R2D41
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000

theorem actual_2quotient_finite :
    Finite (E41.Point ⧸ (zsmulAddGroupHom (α := E41.Point) 2).range) := by
  have hsub : (δh.range : Set (Q2 × Q2)) ⊆ (S : Set _) := by
    rintro z ⟨P, rfl⟩
    exact δh_img P
  letI : Finite δh.range := (S.finite_toSet.subset hsub).to_subtype
  haveI : Finite (E41.Point ⧸ δh.ker) :=
    Finite.of_equiv _ (QuotientAddGroup.quotientKerEquivRange δh).symm.toEquiv
  rw [← δh_ker]
  infer_instance

noncomputable def hE41 : E41.Point → ℝ := FullBSDHeight.shortNaiveHeight (1681 : ℚ)

theorem e41_Northcott : Northcott hE41 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (1681 : ℚ) B

theorem e41_height_nonneg : ∀ P : E41.Point, 0 ≤ hE41 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e41_height_parallelogram :
    ∃ C : ℝ, ∀ P Q : E41.Point, |hE41 (P + Q) + hE41 (P - Q) - 2 * (hE41 P + hE41 Q)| ≤ C :=
  FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram (1681 : ℚ) (by norm_num)

theorem E41_group_fg : AddGroup.FG E41.Point := by
  haveI : Finite (E41.Point ⧸ (zsmulAddGroupHom (α := E41.Point) 2).range) := actual_2quotient_finite
  have hq : (nsmulAddMonoidHom (α := E41.Point) 2).range =
      (zsmulAddGroupHom (α := E41.Point) 2).range := by
    ext P
    simp only [AddMonoidHom.mem_range]
    rfl
  have hfin : (nsmulAddMonoidHom (α := E41.Point) 2).range.FiniteIndex := by
    rw [hq]
    exact (AddSubgroup.finiteIndex_iff_finite_quotient).mpr inferInstance
  obtain ⟨C, hC⟩ := e41_height_parallelogram
  exact @AddCommGroup.fg_of_descent' E41.Point _ hE41 C hfin e41_height_nonneg hC e41_Northcott

/-- **E41 Mordell-Weil, no sorried instance.** -/
theorem E41_MordellWeil : Module.Finite ℤ E41.Point :=
  Module.Finite.iff_addGroup_fg.mpr E41_group_fg

end
end R2D41

#print axioms R2D41.actual_2quotient_finite
#print axioms R2D41.E41_group_fg
#print axioms R2D41.E41_MordellWeil
