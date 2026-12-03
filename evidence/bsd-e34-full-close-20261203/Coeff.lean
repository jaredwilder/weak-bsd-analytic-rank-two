import E34Moment
import OneDimensionalCM
open E34Local2 E34ManinCertificate
namespace E34Cert
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
def fast (n : ℕ) : ℤ := quadraticCharacter136 (n%136) * GPT6FastE2605.hcOneDimSqrt n
theorem fast_correct (n : ℕ) (hn : n ≠ 0) :
    (FearlessSquarefreeCoeff.EnQ 34).LFunction n = fast n := by
  rw [true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist n hn,
      E32_LFunction_eq_hc,GPT6FastE2605.true_original_hc_equals_one_dimensional]
  rfl
#print axioms fast_correct
end E34Cert
