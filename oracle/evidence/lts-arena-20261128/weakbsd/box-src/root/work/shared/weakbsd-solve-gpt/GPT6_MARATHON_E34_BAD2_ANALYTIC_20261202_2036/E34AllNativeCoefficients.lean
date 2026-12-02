import E34PublicTwistCharacter
import E34RealBadTwoEulerClose
import E34ActualBad17
import FearlessSquarefreeCoeff
import Mathlib
/-! DIRECT FULL BSD ANALYTIC INPUT: exact Hasse-Weil coeff identity,
for ALL n≥1, actual E34 and actual CM base E32, primitive χ136.
Good p: native true Frobenius point count twist. Bad p17: actual
additive reduction; Bad p2: *NEW original minimal model additive
reduction* kernel proof, not an assumed lemma.
-/
namespace E34AllNative
open FearlessSquarefreeCoeff E34PublicTwist
open E34Bad2 E34ComplexPeriod
noncomputable section
set_option maxHeartbeats 1500000

private theorem chi34_two_zero : chi34 2 = 0 := by
  change ZMod.χ₈ (2:ZMod 8) * (χJ 17 2) = 0
  norm_num [ZMod.χ₈]

private theorem chi34_seventeen_zero : chi34 17 = 0 := by
  have hJ : χJ 17 17 = 0 := chiJ_bad 17 17 (by norm_num) (by decide) (by norm_num)
  change ZMod.χ₈ (17:ZMod 8) * χJ 17 17 = 0
  rw [hJ,mul_zero]

private theorem only_bad_2_17 (p : ℕ) (hp : p.Prime)
    (hbad : ¬ (p ≠ 2 ∧ ¬ (p:ℤ) ∣ (34:ℤ))) : p=2 ∨ p=17 := by
  by_cases hp2 : p=2
  · exact Or.inl hp2
  have hd : (p:ℤ) ∣ (34:ℤ) := by
    by_contra hn
    exact hbad ⟨hp2,hn⟩
  have hdN : p ∣ 2*17 := by
    norm_num at hd ⊢
    exact_mod_cast hd
  rcases (hp.dvd_mul).mp hdN with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp h)

/-- The actual native Hasse-Weil coefficients equal the CM base
quadratic twist for ALL positive Dirichlet indices. -/
theorem actual_E34_complete_coeff_identity
 (m:ℕ)(hm:m≠0) :
 (EnQ 34).LFunction m = chi34 m * E32Q.LFunction m := by
  apply En_coeff_match_v2 (n:=34) (χ:=chi34)
    (fun p _ hp2 _ => by simpa only [Int.cast_ofNat] using chi34_good_prime p hp2)
  · intro p k hp hbad
    rcases only_bad_2_17 p hp hbad with h2 | h17
    · subst p
      rcases k with _ | k
      · simp [(WeierstrassCurve.LFunction_isMultiplicative _).map_one]
      · rw [actual_E34_LFunction_two_pow (k+1) (by omega),chi34_two_zero,
          zero_pow (by omega : k+1 ≠0),zero_mul]
    · subst p
      rcases k with _ | k
      · simp [(WeierstrassCurve.LFunction_isMultiplicative _).map_one]
      · rw [true_E34_actual_bad17_ppow_zero (k+1) (by omega),chi34_seventeen_zero,
          zero_pow (by omega : k+1≠0),zero_mul]
  · exact hm

/-- The true original p-power coefficient identity; derived
without assumptions from the complete native Hasse-Weil equality. -/
theorem true_E34_actual_all_prime_power_coefficients
 (p k : ℕ) (hp:p.Prime) :
 (EnQ 34).LFunction (p^k) =
   (chi34 p)^k * E32Q.LFunction (p^k) := by
  rw [actual_E34_complete_coeff_identity (p^k) (pow_ne_zero k hp.ne_zero)]
  rw [map_pow]

#print axioms true_E34_actual_all_prime_power_coefficients
#print axioms actual_E34_complete_coeff_identity
end
end E34AllNative
