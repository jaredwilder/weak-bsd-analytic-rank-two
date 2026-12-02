import ActualEllipticHeightGroupBridge
/-! True naive elliptic point height from genuine projective x-representation
and uniform symmetric square height distortion. These precisely remove
Stoll's remaining naive-height TODO as far as the projective x map. -/
namespace FullBSDHeight
open Height WeierstrassCurve WeierstrassCurve.Affine CrossCloseOdd
noncomputable section
set_option maxHeartbeats 1500000
variable {K:Type} [Field K] [CharZero K] [DecidableEq K]
  [Height.AdmissibleAbsValues K]

noncomputable def shortNaiveHeight (b:K) (P:(curve b).toAffine.Point) : ℝ :=
  Height.logHeight P.xRep

noncomputable def uniformSym2HeightError : ℝ :=
  (Height.abs_logHeight_sym2_sub_le K).choose

theorem true_sym2_point_height_error (b:K)
  (P Q:(curve b).toAffine.Point) :
  |Height.logHeight (P.sym2x Q) -
     (shortNaiveHeight b P + shortNaiveHeight b Q)| ≤
     (uniformSym2HeightError (K:=K)) := by
  have hpVec : P.xRep = ![P.xRep 0,P.xRep 1] := by
    ext i; fin_cases i <;> rfl
  have hqVec : Q.xRep = ![Q.xRep 0,Q.xRep 1] := by
    ext i; fin_cases i <;> rfl
  have hp : ![P.xRep 0,P.xRep 1] ≠ 0 := by
    rw [←hpVec]
    exact Point.xRep_ne_zero P
  have hq : ![Q.xRep 0,Q.xRep 1] ≠ 0 := by
    rw [←hqVec]
    exact Point.xRep_ne_zero Q
  have hh := (Height.abs_logHeight_sym2_sub_le K).choose_spec hp hq
  change |Height.logHeight (P.sym2x Q) -
    (Height.logHeight P.xRep+Height.logHeight Q.xRep)| ≤ _
  have hhP : Height.logHeight P.xRep =
      Height.logHeight ![P.xRep 0,P.xRep 1] := congrArg Height.logHeight hpVec
  have hhQ : Height.logHeight Q.xRep =
      Height.logHeight ![Q.xRep 0,Q.xRep 1] := congrArg Height.logHeight hqVec
  have hhSym : P.sym2x Q =
      ![P.xRep 0*Q.xRep 0,
        P.xRep 0*Q.xRep 1+P.xRep 1*Q.xRep 0,
        P.xRep 1*Q.xRep 1] := rfl
  rw [hhSym,hhP,hhQ]
  exact hh

#print axioms true_sym2_point_height_error
end
end FullBSDHeight
