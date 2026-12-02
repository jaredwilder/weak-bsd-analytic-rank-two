import E34ActualBad17
import E34UnconditionalAlgebraicRankTwo
/-! Tie THE ACTUAL true minimal-reduction Hasse-Weil E34 coefficients
used in Γ0(32) χ136 twist to the EXACT same native original rational
elliptic curve with UNCONDITIONALLY proven rank exactly two. This
prevents unnoticed model change or restricted surrogates in BSD close. -/
namespace E34ComplexPeriod
open WeierstrassCurve FearlessSquarefreeCoeff
set_option maxHeartbeats 1500000
noncomputable section

theorem true_E34_native_analytic_is_Claude_unconditional_rank2_curve :
  (EnQ 34).toAffine = R2.E := by
  ext <;> norm_num [EnQ,R2.E,R2.Wn,WeierstrassCurve.toAffine]

theorem true_original_E34_analytic_model_algebraic_rank_two :
  Module.finrank ℤ (EnQ 34).toAffine.Point = 2 := by
  rw [true_E34_native_analytic_is_Claude_unconditional_rank2_curve]
  exact E34DirectAnalytic.actual_E34_algebraic_rank_two_no_axiom

#print axioms true_E34_native_analytic_is_Claude_unconditional_rank2_curve
#print axioms true_original_E34_analytic_model_algebraic_rank_two
end
end E34ComplexPeriod
