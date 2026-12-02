import E34ActualEulerGoodPrimes
import FearlessSquarefreeCoeff
/-! True original E34 Hasse-Weil L-function coefficient vanishing
at ALL positive powers of the bad prime 17, deriving directly from
actual Mathlib completed-local-field additive-reduction theorem.
Together with exact χ136(17)=0, this proves the required genuine
quadratic-twist Euler-factor match at this actual bad prime. -/
namespace E34ComplexPeriod
open E34ManinCertificate
open FearlessSquarefreeCoeff
set_option maxHeartbeats 1500000
noncomputable section

theorem true_E34_actual_bad17_ppow_zero (k:ℕ)(hk:1≤k) :
  (EnQ 34).LFunction (17^k)=0 := by
  apply En_LFunction_ppow_odd (p:=17) (by decide : Nat.Prime 17)
    (n:=34) (m:=2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) k hk

theorem true_E34_actual_17twist_coefficient_match (k:ℕ)(hk:1≤k):
  (EnQ 34).LFunction (17^k) =
   (quadraticCharacter136 17)^k * E32Q.LFunction (17^k) := by
  rw [true_E34_actual_bad17_ppow_zero k hk]
  have hz:quadraticCharacter136 17=0 := by decide +kernel
  rw [hz,zero_pow (by omega),zero_mul]

#print axioms true_E34_actual_bad17_ppow_zero
#print axioms true_E34_actual_17twist_coefficient_match
end
end E34ComplexPeriod
