import E2605FastOneDimAllCoefficients
/-! Fast proof of one actual CM coefficient, splitting Jacobi evaluation
from the 1D integer lattice sum so proofs do not unfold large monoid-hom
oracles during kernel reduction. -/
namespace GPT6FastE2605
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem chi29 : (FearlessSquarefreeCoeff.χJ 2605) 29 = 1 := by
  change jacobiSym (29:ℤ) 2605 = 1
  norm_num

theorem hc1D29 : hcOneDimSqrt 29 = -10 := by decide +kernel

theorem coeff1D29 : fastE2605Coeff1D 29 = -10 := by
  unfold fastE2605Coeff1D
  rw [chi29, hc1D29]
  norm_num

theorem actual_e2605_29 : (FearlessSquarefreeAnalytic.W 2605).LFunction 29 = -10 := by
  rw [actual_E2605_coefficient_equals_1D_sqrt_certificate 29 (by decide)]
  exact coeff1D29

#print axioms hc1D29
#print axioms actual_e2605_29
end GPT6FastE2605
