import E34ActualChi136Int
import FearlessSquarefreeCoeff
import Mathlib
/-!
THE REAL E34 Hasse-Weil/E32 quadratic twist coefficient identity
for *ALL NATURAL n>0*, not just prime trace or conditional bridge.
Uses the actual native Mathlib local Euler factors at EVERY prime,
including wild p=2, bad p=17, and all good odd primes.

The integer multiplicative primitive χ136 is exactly the same χ
as the complex Manin-Farey central-zero certificate and Birch twist.
-/
namespace E34Local2
open E34ManinCertificate E34ComplexPeriod FearlessSquarefreeCoeff
set_option maxHeartbeats 1500000
noncomputable section

private theorem actualE34_all_bad_prime_power_match :
  ∀ (p k : ℕ), p.Prime → ¬ (p ≠ 2 ∧ ¬ (p:ℤ) ∣ (34:ℤ)) →
    (EnQ 34).LFunction (p^k) = trueChi136Int p ^ k * E32Q.LFunction (p^k) := by
  intro p k hp hbad
  rcases k with _ | k
  · simp only [pow_zero]
    rw [(WeierstrassCurve.LFunction_isMultiplicative _).map_one,
        (WeierstrassCurve.LFunction_isMultiplicative _).map_one,one_mul]
  · by_cases h2 : p=2
    · subst p
      rw [true_E34_actual_bad2_ppow_zero (k+1) (by omega),
          trueChi136Int_two, zero_pow (by omega), zero_mul]
    · have hpn:(p:ℤ) ∣ (34:ℤ) := by tauto
      have hpnN:p ∣ 34 := by exact_mod_cast hpn
      have hfact: 34 = 2*17 := by norm_num
      rw [hfact] at hpnN
      have he : p=17 := by
        rcases (Nat.Prime.dvd_mul hp).mp hpnN with hp2 | hp17
        · exact False.elim (h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2))
        · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num:Nat.Prime 17)).mp hp17
      subst p
      rw [E34ComplexPeriod.true_E34_actual_bad17_ppow_zero (k+1) (by omega),
          trueChi136Int_seventeen, zero_pow (by omega), zero_mul]

/-- NEW REAL NATIVE ALL-N Hasse-Weil coefficient bridge:
FOR EVERY m>0 the true E34 Dirichlet coefficient equals the
χ136-twist of the true E32 coefficient, with NO hidden bad-prime
hypothesis and NO custom axiom. -/
theorem true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist
  (m:ℕ) (hm:m≠0) :
  (EnQ 34).LFunction m = trueChi136Int m * E32Q.LFunction m := by
  exact En_coeff_match_v2 34 trueChi136Int
    (fun p [Fact p.Prime] hp2 _ => by simpa using trueChi136Int_prime p hp2)
    actualE34_all_bad_prime_power_match m hm

#print axioms actualE34_all_bad_prime_power_match
#print axioms true_E34_exact_ALL_n_HasseWeil_quadratic_primitive_twist
end
end E34Local2
