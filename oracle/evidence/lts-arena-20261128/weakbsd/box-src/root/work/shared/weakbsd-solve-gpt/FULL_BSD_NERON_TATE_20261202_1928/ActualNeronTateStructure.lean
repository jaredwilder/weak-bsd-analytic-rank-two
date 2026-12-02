import ActualNeronTateExactQuadratic
/-! True arithmetic geometry of the newly constructed genuine
Néron–Tate canonical height: 0-height at identity, symmetry under
inversion, nonnegativity on every actual elliptic point. -/
namespace FullBSDNT
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDDiagonal
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

theorem trueNeronTateHeight_zero (b:K)(hb:b≠0) :
  trueNeronTateHeight b hb (0:(curve b).toAffine.Point)=0 := by
  have hh:=trueNeronTateHeight_doubling b hb
    (0:(curve b).toAffine.Point)
  simp only [zero_add] at hh
  linarith

theorem trueNeronTateHeight_neg (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  trueNeronTateHeight b hb (-P)=trueNeronTateHeight b hb P := by
  have hh:=trueNeronTateHeight_quadratic_parallelogram b hb
    (0:(curve b).toAffine.Point) P
  rw [zero_add,zero_sub,trueNeronTateHeight_zero] at hh
  linarith

theorem trueNeronTateHeight_nonnegative (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  0≤trueNeronTateHeight b hb P := by
  have ht:=trueNeronTateHeight_limit b hb P
  apply ge_of_tendsto ht
  filter_upwards with n
  apply div_nonneg
  · exact Height.logHeight_nonneg _
  · exact pow_nonneg (by norm_num : (0:ℝ)≤4) n

#print axioms trueNeronTateHeight_zero
#print axioms trueNeronTateHeight_neg
#print axioms trueNeronTateHeight_nonnegative
end
end FullBSDNT
