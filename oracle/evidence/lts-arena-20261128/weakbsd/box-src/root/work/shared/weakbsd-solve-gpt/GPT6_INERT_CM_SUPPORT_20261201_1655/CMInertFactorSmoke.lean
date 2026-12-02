import CMInertFactorZero
namespace GPT6CMInert
set_option maxHeartbeats 10000000

theorem actual_zero_21629_by_exact_43_factor :
  GPT6FastE2605.fastE2605Coeff1D 21629 = 0 := by
  have h := fast1D_zero_inert_factor 43 0 503 (by decide) (by decide) (by decide)
  exact h
#print axioms actual_zero_21629_by_exact_43_factor
end GPT6CMInert
