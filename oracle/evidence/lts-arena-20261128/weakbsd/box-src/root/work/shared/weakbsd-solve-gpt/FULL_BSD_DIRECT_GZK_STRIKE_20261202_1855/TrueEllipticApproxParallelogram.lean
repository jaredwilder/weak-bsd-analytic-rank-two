import TrueShortNaiveHeight
/-! True actual E_b POINT GROUP logarithmic naive-height approximate
parallelogram law for distinct x-coordinates, not just height of
formal polynomials. Real W=curve b and Mathlib group +/− used
throughout. Exactly the classical groundwork for Néron–Tate height.
Diagonal x(P)=x(Q) is the separately remaining algebraic case. -/
namespace FullBSDHeight
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

theorem true_short_elliptic_point_height_approximate_parallelogram
    (b:K) (hb:b≠0) :
  ∃ C:ℝ,∀ (x1 y1 x2 y2:K)
    (h1:(curve b).toAffine.Nonsingular x1 y1)
    (h2:(curve b).toAffine.Nonsingular x2 y2)
    (hx:x1≠x2),
    let P:(curve b).toAffine.Point := Point.some x1 y1 h1
    let Q:(curve b).toAffine.Point := Point.some x2 y2 h2
    |(shortNaiveHeight b (P+Q)+shortNaiveHeight b (P-Q)) -
      2*(shortNaiveHeight b P+shortNaiveHeight b Q)| ≤ C := by
  obtain ⟨C,hC⟩:=actual_short_elliptic_group_height_approximate_parallelogram b hb
  let D:ℝ:=uniformSym2HeightError (K:=K)
  refine ⟨C+3*D,?_⟩
  intro x1 y1 x2 y2 h1 h2 hx
  dsimp only
  let P:(curve b).toAffine.Point := Point.some x1 y1 h1
  let Q:(curve b).toAffine.Point := Point.some x2 y2 h2
  let S := fun (A B:(curve b).toAffine.Point) => Height.logHeight (A.sym2x B)
  let H := shortNaiveHeight b
  have hmap : |S (P+Q) (P-Q)-2*S P Q|≤C := hC x1 y1 x2 y2 h1 h2 hx
  have hout : |S (P+Q) (P-Q) - (H (P+Q)+H (P-Q))| ≤ D :=
    true_sym2_point_height_error b (P+Q) (P-Q)
  have hin : |S P Q -(H P+H Q)|≤D := true_sym2_point_height_error b P Q
  rcases abs_le.mp hmap with ⟨hml,hmr⟩
  rcases abs_le.mp hout with ⟨hol,hor⟩
  rcases abs_le.mp hin with ⟨hil,hir⟩
  change |(H (P+Q)+H (P-Q))-2*(H P+H Q)|≤C+3*D
  apply abs_le.mpr
  constructor <;> linarith

#print axioms true_short_elliptic_point_height_approximate_parallelogram
end
end FullBSDHeight
