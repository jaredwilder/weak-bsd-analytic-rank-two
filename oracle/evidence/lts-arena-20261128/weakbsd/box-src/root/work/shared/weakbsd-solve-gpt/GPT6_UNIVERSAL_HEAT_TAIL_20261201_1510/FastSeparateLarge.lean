import E2605FastOneDimAllCoefficients
/-! Runtime feasibility probe: a true E2605 coefficient near the
100000-term original cutoff, with the Jacobi symbol separated from
the one-dimensional lattice sum for kernel efficient reduction. -/
namespace GPT6FastE2605
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

theorem chi99997 : (FearlessSquarefreeCoeff.χJ 2605) 99997 = 1 := by
  change jacobiSym (99997:ℤ) 2605 = 1
  norm_num

theorem hc1D99997 : hcOneDimSqrt 99997 = 342 := by decide +kernel

theorem coeff1D99997 : fastE2605Coeff1D 99997 = 342 := by
  unfold fastE2605Coeff1D
  rw [chi99997,hc1D99997]
  norm_num

theorem actual_e2605_99997 : (FearlessSquarefreeAnalytic.W 2605).LFunction 99997 = 342 := by
  rw [actual_E2605_coefficient_equals_1D_sqrt_certificate 99997 (by decide)]
  exact coeff1D99997

#print axioms hc1D99997
#print axioms actual_e2605_99997
end GPT6FastE2605
