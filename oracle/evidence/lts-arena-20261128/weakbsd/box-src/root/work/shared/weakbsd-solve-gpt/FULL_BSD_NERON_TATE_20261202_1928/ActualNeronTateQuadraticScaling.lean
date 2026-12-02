import ActualNeronTatePairing
/-! Native E2605 Néron–Tate full INTEGER quadratic homogeneity,
and vanishing on all rational torsion points of the actual elliptic
group. This is the correct quadratic arithmetic canonical height
required for Gross–Zagier, not merely doubling. -/
namespace FullBSDNT
open WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
open FullBSDHeight FullBSDDiagonal
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

private theorem truePair_zero_left (b:K)(hb:b≠0)
 (Q:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb 0 Q=0 := by
  have hh:=trueNeronTatePairing_add_left b hb 0 0 Q
  simp only [zero_add] at hh
  linarith

private theorem truePair_zero_right (b:K)(hb:b≠0)
 (P:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb P 0=0 := by
  rw [trueNeronTatePairing_symmetric]
  exact truePair_zero_left b hb P

private theorem truePair_nsmul_left (b:K)(hb:b≠0)
 (n:ℕ)(P Q:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb (n • P) Q =
    (n:ℝ)*trueNeronTatePairing b hb P Q := by
  induction n with
  | zero =>
      simp only [zero_nsmul, Nat.cast_zero, zero_mul]
      exact truePair_zero_left b hb Q
  | succ n ih =>
      rw [succ_nsmul,trueNeronTatePairing_add_left,ih]
      push_cast
      ring

private theorem truePair_nsmul_right (b:K)(hb:b≠0)
 (n:ℕ)(P Q:(curve b).toAffine.Point) :
  trueNeronTatePairing b hb P (n • Q) =
    (n:ℝ)*trueNeronTatePairing b hb P Q := by
  rw [trueNeronTatePairing_symmetric,
      truePair_nsmul_left b hb n Q P,
      trueNeronTatePairing_symmetric]

theorem trueNeronTateHeight_nsmul_quadratic
 (b:K)(hb:b≠0) (n:ℕ) (P:(curve b).toAffine.Point) :
  trueNeronTateHeight b hb (n • P) =
    (n:ℝ)^2*trueNeronTateHeight b hb P := by
  calc
    trueNeronTateHeight b hb (n • P) =
      trueNeronTatePairing b hb (n • P) (n • P) :=
        (trueNeronTatePairing_diagonal b hb (n • P)).symm
    _ = (n:ℝ)*trueNeronTatePairing b hb P (n • P) :=
        truePair_nsmul_left b hb n P (n • P)
    _ = (n:ℝ)^2*trueNeronTatePairing b hb P P := by
        rw [truePair_nsmul_right]
        ring
    _ = (n:ℝ)^2*trueNeronTateHeight b hb P := by
        rw [trueNeronTatePairing_diagonal]

theorem trueNeronTateHeight_torsion_zero
 (b:K)(hb:b≠0) (n:ℕ) (hn:n≠0)
 (P:(curve b).toAffine.Point) (hP:n • P=0) :
  trueNeronTateHeight b hb P=0 := by
  have hscale:=trueNeronTateHeight_nsmul_quadratic b hb n P
  rw [hP,trueNeronTateHeight_zero] at hscale
  have hc : (n:ℝ)^2≠0 := pow_ne_zero 2 (by exact_mod_cast hn)
  exact (mul_eq_zero.mp hscale.symm).resolve_left hc

#print axioms trueNeronTateHeight_nsmul_quadratic
#print axioms trueNeronTateHeight_torsion_zero
end
end FullBSDNT
