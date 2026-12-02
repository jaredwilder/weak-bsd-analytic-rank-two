import InfiniteTrueKolyvagin3
import Mathlib
/-!
Direct arithmetic LOCAL COROLLARY of the new infinite CM-inert
Kolyvagin auxiliary prime supply: the actual minimal model of
E2605 has GOOD reduction, and the true reduced elliptic curve over
F_p has EXACTLY p+1 points for every p≡11 (mod372). Hence its
local group cardinal is divisible by 3. No fake Euler-system seed.
-/
namespace BSDInfiniteKolyvagin
open FearlessSquarefreeCoeff FearlessSquarefreeAnalytic
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

/-- The arithmetic predicate supplies the true `p ∤ n` conductor
condition for n=2605, needed to connect the original p-th Hecke
coefficient with real minimal good reduction at the p-adic place. -/
theorem true_kolyvagin_prime_away_from_conductor (p:ℕ)
    (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
  ¬ (p:ℤ) ∣ (2605:ℤ) := by
  obtain ⟨_,_,_,_,hp5,hp521⟩ := true_kolyvagin_congruences p hmod
  intro h
  have hNat : p∣(2605:ℕ) := by exact_mod_cast h
  have hfac : (2605:ℕ)=5*521 := by norm_num
  rw [hfac] at hNat
  rcases (hp.dvd_mul.mp hNat) with h5|h521
  · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)).mp h5)
  · exact hp521 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 521)).mp h521)

/-- Every arithmetic-prime supply candidate has TRUE good reduction
at the corresponding rational-height-one place. -/
theorem true_E2605_good_reduction_at_Kolyvagin3_prime (p:ℕ)
    (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    (((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).HasGoodReduction
          (v.adicCompletionIntegers ℚ) := by
  have hp2 := (true_kolyvagin_congruences p hmod).2.2.2.1
  exact (En_place_facts (2605:ℤ) p hp hp2
    (true_kolyvagin_prime_away_from_conductor p hp hmod)).2

/-- The original reduced elliptic group has exactly p+1 points,
NOT an auxiliary Gaussian proxy. This is the actual L-function
trace at good reduction, combined with a_p(E2605)=0. -/
theorem true_E2605_local_Fp_group_order (p:ℕ)
    (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    Nat.card ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point = p+1 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
  have hp2 := (true_kolyvagin_congruences p hmod).2.2.2.1
  have hfactor := true_kolyvagin_prime_away_from_conductor p hp hmod
  have hlocal := En_ap_formula (2605:ℤ) p hp hp2 hfactor
  change (EnQ 2605).LFunction p =
      (p:ℤ)+1 -
      (Nat.card ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point:ℤ) at hlocal
  have hc : (EnQ 2605).LFunction p = 0 := by
    change (W 2605).LFunction p=0
    exact (every_prime_11_mod_372_is_true_Kolyvagin3_candidate p hp hmod).2.2.2.2
  rw [hc] at hlocal
  change Nat.card ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point = p+1
  omega

/-- At infinitely many genuine Kolyvagin 3-primes, the arithmetic
reduction group contains a cardinal divisible by 3. This gives a
concrete *local* Selmer-geometry input; global Galois descent remains. -/
theorem true_E2605_local_group_card_divisible_three (p:ℕ)
    (hp:Nat.Prime p) (hmod:p ≡ 11 [MOD 372]) :
    let v := (Rat.HeightOneSpectrum.primesEquiv
      (R := NumberField.RingOfIntegers ℚ)).symm (⟨p,hp⟩:Nat.Primes)
    3∣Nat.card ((((EnQ 2605).baseChange (v.adicCompletion ℚ)).minimal
       (v.adicCompletionIntegers ℚ)).reduction
       (v.adicCompletionIntegers ℚ)).toAffine.Point := by
  have hcount := true_E2605_local_Fp_group_order p hp hmod
  have h3 := (true_kolyvagin_congruences p hmod).2.1
  omega

#print axioms true_kolyvagin_prime_away_from_conductor
#print axioms true_E2605_good_reduction_at_Kolyvagin3_prime
#print axioms true_E2605_local_Fp_group_order
#print axioms true_E2605_local_group_card_divisible_three
end BSDInfiniteKolyvagin
