import E34Actual2Quotient
import AllEllipticHeightParallelogram
import TrueEllipticHeightNorthcott
import Mathlib.GroupTheory.Descent
namespace R2D
open WeierstrassCurve WeierstrassCurve.Affine Height
noncomputable section
set_option maxHeartbeats 2500000
noncomputable def hE34 : E34.Point → ℝ :=
  FullBSDHeight.shortNaiveHeight (1156:ℚ)

theorem e34_Northcott_true : Northcott hE34 := by
  refine ⟨?_⟩
  intro B
  exact FullBSDNorthcott.true_short_height_Northcott (1156:ℚ) B

theorem e34_height_nonneg_true : ∀ P:E34.Point,0≤hE34 P := by
  intro P
  exact Height.logHeight_nonneg P.xRep

theorem e34_height_parallelogram_true :
  ∃ C:ℝ,∀P Q:E34.Point,
  |hE34 (P+Q) + hE34 (P-Q)-2*(hE34 P+hE34 Q)| ≤ C := by
  exact FullBSDDiagonal.true_short_ALL_elliptic_point_height_approximate_parallelogram
    (1156:ℚ) (by norm_num)

#print axioms e34_Northcott_true
#print axioms e34_height_parallelogram_true
end
end R2D
