import QuadraticHeightFromBounded
/-! True actual E2605 Néron–Tate CANONICAL HEIGHT exact quadratic
identity, not merely a bounded approximation, on the full native
elliptic group (zero, doubles, torsion, all points). This is the
height pairing prerequisite to Gross–Zagier, not assumed as an axiom. -/
namespace FullBSDNT
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDDiagonal
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

theorem trueNeronTateHeight_quadratic_parallelogram
 (b:K)(hb:b≠0) (P Q:(curve b).toAffine.Point) :
  trueNeronTateHeight b hb (P+Q)+trueNeronTateHeight b hb (P-Q)=
    2*(trueNeronTateHeight b hb P+trueNeronTateHeight b hb Q) := by
  obtain ⟨D,happ⟩:=true_short_ALL_elliptic_point_height_approximate_parallelogram b hb
  exact exact_quadratic_parallelogram
    (shortNaiveHeight b) (trueNeronTateHeight b hb)
    (trueNTConstant b hb/3) D
    (trueNeronTateHeight_bounded_vs_naive b hb) happ
    (trueNeronTateHeight_doubling b hb) P Q

#print axioms trueNeronTateHeight_quadratic_parallelogram
end
end FullBSDNT
