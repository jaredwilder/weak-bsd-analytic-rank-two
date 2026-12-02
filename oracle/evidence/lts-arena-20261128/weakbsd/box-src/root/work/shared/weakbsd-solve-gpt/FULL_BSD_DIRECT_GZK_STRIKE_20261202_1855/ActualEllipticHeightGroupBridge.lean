import ActualEllipticGroupAddSubMap
/-! True bridge from the ACTUAL elliptic group addition/subtraction
(P+Q,P−Q) to Stoll's projective-height polynomial under x(P)≠x(Q).
This directly closes one of the TODOs in Mathlib's unfinished
NumberTheory.Height.EllipticCurve development for this j1728 family.
Not yet Neron–Tate/global Gross–Zagier. -/
namespace FullBSDHeight
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

 theorem actual_elliptic_height_group_addsub_identity
    (b x1 y1 x2 y2:K)
    (h1:(curve b).toAffine.Nonsingular x1 y1)
    (h2:(curve b).toAffine.Nonsingular x2 y2)
    (hx:x1≠x2) :
  let P:(curve b).toAffine.Point := Point.some x1 y1 h1
  let Q:(curve b).toAffine.Point := Point.some x2 y2 h2
  Height.logHeight (fun i:Fin 3 => ((curve b).addSubMap i).eval (P.sym2x Q)) =
  Height.logHeight ((P+Q).sym2x (P-Q)) := by
  dsimp only
  rw [actual_short_group_addsubmap_of_x_ne b x1 y1 x2 y2 h1 h2 hx]
  have hc : (x1-x2)^2≠0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  let v : Fin 3 → K :=
    ((Point.some x1 y1 h1)+(Point.some x2 y2 h2)).sym2x
       ((Point.some x1 y1 h1)-(Point.some x2 y2 h2))
  have heq : (fun i:Fin 3 => (x1-x2)^2*v i) = (x1-x2)^2 • v := by
    funext i
    simp [Pi.smul_apply,smul_eq_mul]
  change Height.logHeight (fun i:Fin 3 => (x1-x2)^2*v i) = Height.logHeight v
  rw [heq]
  exact Height.logHeight_smul_eq_logHeight v hc

theorem actual_short_elliptic_group_height_approximate_parallelogram
    (b:K) (hb:b≠0) :
  ∃ C:ℝ,∀ (x1 y1 x2 y2:K)
    (h1:(curve b).toAffine.Nonsingular x1 y1)
    (h2:(curve b).toAffine.Nonsingular x2 y2)
    (hx:x1≠x2),
    let P:(curve b).toAffine.Point := Point.some x1 y1 h1
    let Q:(curve b).toAffine.Point := Point.some x2 y2 h2
    |Height.logHeight ((P+Q).sym2x (P-Q)) -
      2*Height.logHeight (P.sym2x Q)| ≤ C := by
  letI : (curve b).IsElliptic := curve_elliptic b hb
  obtain ⟨C,hC⟩:= WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le (curve b)
  refine ⟨C,?_⟩
  intro x1 y1 x2 y2 h1 h2 hx
  dsimp only
  have hI:= actual_elliptic_height_group_addsub_identity b x1 y1 x2 y2 h1 h2 hx
  rw [←hI]
  exact hC ((Point.some x1 y1 h1).sym2x (Point.some x2 y2 h2))

#print axioms actual_elliptic_height_group_addsub_identity
#print axioms actual_short_elliptic_group_height_approximate_parallelogram
end
end FullBSDHeight
