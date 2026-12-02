import ActualNeronTateDefiniteness
/-! Precisely standard Néron–Tate convention: the canonical Weil
x-coordinate height limit is divided by TWO, not silently equated
to the standard height. This normalization matters for the true
Gross–Zagier derivative / Heegner-point height leading constant.
On the ACTUAL elliptic native number field group, this GZ-normalized
height is positive definite modulo real torsion, satisfies the exact
quadratic parallelogram and n² scaling, and its symmetric bilinear
pairing is derived from genuine algebraic elliptic points. -/
namespace FullBSDGZHeight
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDNT FullBSDNorthcott
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
 [NumberField K]

noncomputable def standardNTHeight (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) : ℝ :=
 trueNeronTateHeight b hb P/2

noncomputable def standardNTPairing (b:K)(hb:b≠0)
 (P Q:(curve b).toAffine.Point) : ℝ :=
 trueNeronTatePairing b hb P Q/2

theorem standardNTHeight_exact_quadratic (b:K)(hb:b≠0)
 (P Q:(curve b).toAffine.Point) :
  standardNTHeight b hb (P+Q)+standardNTHeight b hb (P-Q)=
  2*(standardNTHeight b hb P+standardNTHeight b hb Q) := by
  unfold standardNTHeight
  rw [←add_div]
  rw [trueNeronTateHeight_quadratic_parallelogram]
  ring

theorem standardNTHeight_integral_scaling (b:K)(hb:b≠0)
 (n:ℕ)(P:(curve b).toAffine.Point) :
  standardNTHeight b hb (n • P)=(n:ℝ)^2*standardNTHeight b hb P := by
  unfold standardNTHeight
  rw [trueNeronTateHeight_nsmul_quadratic]
  ring

theorem standardNTHeight_zero_iff_actual_torsion (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  standardNTHeight b hb P=0 ↔ ∃ k:ℤ, k≠0 ∧ k • P=0 := by
  unfold standardNTHeight
  rw [div_eq_zero_iff]
  simpa using trueNeronTate_zero_iff_integer_torsion b hb P

theorem standardNTHeight_positive_iff_nontorsion (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  0<standardNTHeight b hb P ↔ ¬∃ k:ℤ,k≠0 ∧ k • P=0 := by
  unfold standardNTHeight
  rw [div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)]
  exact trueNeronTate_positive_iff_nontorsion b hb P

theorem standardNTPairing_symmetric (b:K)(hb:b≠0)
 (P Q:(curve b).toAffine.Point) :
  standardNTPairing b hb P Q=standardNTPairing b hb Q P := by
  exact congrArg (· / 2) (trueNeronTatePairing_symmetric b hb P Q)

theorem standardNTPairing_add_left (b:K)(hb:b≠0)
 (P Q R:(curve b).toAffine.Point) :
  standardNTPairing b hb (P+Q) R=
     standardNTPairing b hb P R+standardNTPairing b hb Q R := by
  unfold standardNTPairing
  rw [trueNeronTatePairing_add_left]
  ring

theorem standardNTPairing_add_right (b:K)(hb:b≠0)
 (P Q R:(curve b).toAffine.Point) :
  standardNTPairing b hb P (Q+R)=
     standardNTPairing b hb P Q+standardNTPairing b hb P R := by
  unfold standardNTPairing
  rw [trueNeronTatePairing_add_right]
  ring

theorem standardNTPairing_diagonal (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  standardNTPairing b hb P P=standardNTHeight b hb P := by
  exact congrArg (· / 2) (trueNeronTatePairing_diagonal b hb P)

#print axioms standardNTHeight_exact_quadratic
#print axioms standardNTHeight_integral_scaling
#print axioms standardNTHeight_zero_iff_actual_torsion
#print axioms standardNTHeight_positive_iff_nontorsion
#print axioms standardNTPairing_symmetric
#print axioms standardNTPairing_add_left
#print axioms standardNTPairing_add_right
#print axioms standardNTPairing_diagonal
end
end FullBSDGZHeight
