import AllPointAddSubMap
/-! Native Mathlib elliptic group ALL-POINT approximate parallelogram
law on the true naive x-projective logarithmic Weil height.
Completes the missing j1728 family case of the Stoll Mathlib
TODO, with uniform constant for ALL P,Q including the zero point,
diagonal P=±Q and actual 2-torsion. No guessed equality/axiom. -/
namespace FullBSDDiagonal
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd FullBSDHeight
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

theorem true_short_all_group_height_map_identity
 (b:K) (hb:b≠0) (P Q:(curve b).toAffine.Point) :
  Height.logHeight (fun i:Fin 3=> ((curve b).addSubMap i).eval (P.sym2x Q)) =
  Height.logHeight ((P+Q).sym2x (P-Q)) := by
  obtain ⟨c,hc,he⟩:=true_short_all_points_addsubmap_scalar b hb P Q
  rw [he]
  have heq : (fun i:Fin 3=>c*((P+Q).sym2x (P-Q)) i) =
      c • ((P+Q).sym2x (P-Q)) := by
    funext i; simp [Pi.smul_apply,smul_eq_mul]
  rw [heq]
  exact Height.logHeight_smul_eq_logHeight _ hc

theorem true_short_all_group_symmetric_height_approximate_law (b:K)(hb:b≠0) :
  ∃ C:ℝ,∀P Q:(curve b).toAffine.Point,
    |Height.logHeight ((P+Q).sym2x (P-Q)) -
      2*Height.logHeight (P.sym2x Q)| ≤C := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  obtain ⟨C,hC⟩ :=
    WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le (curve b)
  refine ⟨C,?_⟩
  intro P Q
  rw [←true_short_all_group_height_map_identity b hb P Q]
  exact hC (P.sym2x Q)

theorem true_short_ALL_elliptic_point_height_approximate_parallelogram
  (b:K) (hb:b≠0) :
  ∃ C:ℝ,∀P Q:(curve b).toAffine.Point,
   |(shortNaiveHeight b (P+Q)+shortNaiveHeight b (P-Q)) -
     2*(shortNaiveHeight b P+shortNaiveHeight b Q)| ≤ C := by
  obtain ⟨C,hC⟩ := true_short_all_group_symmetric_height_approximate_law b hb
  let D:ℝ:=uniformSym2HeightError (K:=K)
  refine ⟨C+3*D,?_⟩
  intro P Q
  let S := fun (A B:(curve b).toAffine.Point) => Height.logHeight (A.sym2x B)
  let H := shortNaiveHeight b
  have hmap : |S (P+Q) (P-Q)-2*S P Q|≤C := hC P Q
  have hout : |S (P+Q) (P-Q) - (H (P+Q)+H (P-Q))| ≤ D :=
    true_sym2_point_height_error b (P+Q) (P-Q)
  have hin : |S P Q -(H P+H Q)|≤D := true_sym2_point_height_error b P Q
  rcases abs_le.mp hmap with ⟨hml,hmr⟩
  rcases abs_le.mp hout with ⟨hol,hor⟩
  rcases abs_le.mp hin with ⟨hil,hir⟩
  change |(H (P+Q)+H (P-Q))-2*(H P+H Q)|≤C+3*D
  apply abs_le.mpr
  constructor <;> linarith

#print axioms true_short_all_group_height_map_identity
#print axioms true_short_all_group_symmetric_height_approximate_law
#print axioms true_short_ALL_elliptic_point_height_approximate_parallelogram
end
end FullBSDDiagonal
