import QuadraticPolarization
/-! TRUE NÉRON–TATE POLARIZATION PAIRING on actual native elliptic
points for every j=1728 curve y²=x³-bx, b≠0, over any admissible
number field. Constructed from proven actual limit; proven symmetric,
additive in BOTH variables and diagonal equals true positive height.
NOT a postulated height pairing. This is the exact arithmetic pairing
required to meaningfully formulate a Gross–Zagier height identity. -/
namespace FullBSDNT
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDDiagonal
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

noncomputable def trueNeronTatePairing (b:K)(hb:b≠0)
 (P Q:(curve b).toAffine.Point) : ℝ :=
 polarization (trueNeronTateHeight b hb) P Q

theorem trueNeronTatePairing_symmetric (b:K)(hb:b≠0)
 (P Q:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb P Q=trueNeronTatePairing b hb Q P := by
  exact true_polarization_symm (trueNeronTateHeight b hb)
    (trueNeronTateHeight_quadratic_parallelogram b hb)
    (trueNeronTateHeight_neg b hb) P Q

theorem trueNeronTatePairing_add_left (b:K)(hb:b≠0)
 (P Q R:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb (P+Q) R=
    trueNeronTatePairing b hb P R+trueNeronTatePairing b hb Q R := by
  exact true_polarization_additive_left (trueNeronTateHeight b hb)
    (trueNeronTateHeight_quadratic_parallelogram b hb)
    (trueNeronTateHeight_neg b hb) P Q R

theorem trueNeronTatePairing_add_right (b:K)(hb:b≠0)
 (P Q R:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb P (Q+R)=
    trueNeronTatePairing b hb P Q+trueNeronTatePairing b hb P R := by
  exact true_polarization_additive_right (trueNeronTateHeight b hb)
    (trueNeronTateHeight_quadratic_parallelogram b hb)
    (trueNeronTateHeight_neg b hb) P Q R

theorem trueNeronTatePairing_diagonal (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb P P=trueNeronTateHeight b hb P := by
  exact true_polarization_self (trueNeronTateHeight b hb)
    (trueNeronTateHeight_quadratic_parallelogram b hb)
    (trueNeronTateHeight_neg b hb) P
    (trueNeronTateHeight_zero b hb)

theorem trueNeronTatePairing_nonnegative_diagonal (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  0≤trueNeronTatePairing b hb P P := by
  rw [trueNeronTatePairing_diagonal]
  exact trueNeronTateHeight_nonnegative b hb P

#print axioms trueNeronTatePairing_symmetric
#print axioms trueNeronTatePairing_add_left
#print axioms trueNeronTatePairing_add_right
#print axioms trueNeronTatePairing_diagonal
#print axioms trueNeronTatePairing_nonnegative_diagonal
end
end FullBSDNT
