import E34ActualEulerAtTwo
import E34ActualBad17
import E34LocalChiBridge
import Mathlib
/-! True original, unspecialized E34 native Hasse-Weil factor at p2.
The last BAD PRIME remaining after true p17 and all good odd primes.
Uses real minimal-model additive-reduction proof at native rational
adic place; no assumption or sorry. -/
namespace E34Bad2
open IsDedekindDomain NumberField WeierstrassCurve FearlessSquarefreeCoeff
open E34ComplexPeriod E34ManinCertificate
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_E34_LFunction_two_pow (k:ℕ) (hk:1≤k) :
  (EnQ 34).LFunction (2^k) = 0 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
    (R:=NumberField.RingOfIntegers ℚ)).symm (⟨2,Nat.prime_two⟩:Nat.Primes)
  have hp2 : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = 2 :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hv : v.asIdeal = Ideal.span {((2:ℤ):NumberField.RingOfIntegers ℚ)} := by
    rw [place_asIdeal_eq, hp2]
    rfl
  exact E34_LFunction_two_pow v hv hp2 k hk

theorem actual_E34_chi136_bad_two_factor (k:ℕ)(hk:1≤k) :
  (EnQ 34).LFunction (2^k) =
   (actualQuadraticCharacter136 (2:ZMod 136))^k * E32Q.LFunction (2^k) := by
  rw [actual_E34_LFunction_two_pow k hk]
  have hc : actualQuadraticCharacter136 (2:ZMod 136)=0 := by
    rw [actualQuadraticCharacter136_correct]
    change ((quadraticCharacter136 2:ℤ):ℂ)=0
    norm_num [quadraticCharacter136]
  simp only [hc, zero_pow (by omega : k≠0),zero_mul]
  simp

#print axioms actual_E34_LFunction_two_pow
#print axioms actual_E34_chi136_bad_two_factor
end
end E34Bad2
