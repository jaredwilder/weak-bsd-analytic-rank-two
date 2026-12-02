import Actual2605Dirichlet
import Mathlib
/-!
This discharges the ACTUAL 2605 primitivity obstruction by exact
nonresidue witnesses 6 mod 521 and 522 mod 5 and COMPLETE divisor
enumeration of 2605. No hypothetical primitive character is assumed.
-/
namespace GPT6HardGZK
open DirichletCharacter Complex
set_option maxHeartbeats 100000000
set_option maxRecDepth 10000

/-- If χ factors through a smaller modulus, two integers coprime to
2605 and congruent modulo d must have the SAME character value. -/
theorem chi2605_factor_equal_values (d:ℕ)
    (hf:χ2605.FactorsThrough d) (a b:ℤ)
    (ha:IsCoprime a (2605:ℤ)) (hb:IsCoprime b (2605:ℤ))
    (heq:(a:ZMod d)=(b:ZMod d)) :
   χ2605 (a:ZMod 2605)=χ2605 (b:ZMod 2605) := by
  obtain ⟨hd,ψ,hψ⟩ := hf
  rw [hψ,DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd ha,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hd hb,heq]

private theorem chione : χ2605 ((1:ℤ):ZMod 2605)=(1:ℂ) := by
  simpa only [Int.cast_one] using chi2605_one
private theorem chisix : χ2605 ((6:ℤ):ZMod 2605)=(-1:ℂ) := by
  simpa only [Int.cast_ofNat] using chi2605_six
private theorem chi522 : χ2605 ((522:ℤ):ZMod 2605)=(-1:ℂ) := by
  simpa only [Int.cast_ofNat] using chi2605_522

/-- Nontrivial 521-component: 1 and 6 have same residue modulo 5,
but χ2605 values 1,-1. -/
theorem chi2605_not_factor_five : ¬ χ2605.FactorsThrough 5 := by
  intro h
  have heq : ((1:ℤ):ZMod 5)=((6:ℤ):ZMod 5) := by decide
  have hh := chi2605_factor_equal_values 5 h 1 6 (by decide) (by decide) heq
  rw [chione,chisix] at hh
  norm_num at hh

/-- Nontrivial 5-component: 1 and 522 have same residue modulo 521,
but χ2605 values 1,-1. -/
theorem chi2605_not_factor_521 : ¬ χ2605.FactorsThrough 521 := by
  intro h
  have heq : ((1:ℤ):ZMod 521)=((522:ℤ):ZMod 521) := by decide
  have hh := chi2605_factor_equal_values 521 h 1 522 (by decide) (by decide) heq
  rw [chione,chi522] at hh
  norm_num at hh

theorem chi2605_not_factor_one : ¬ χ2605.FactorsThrough 1 := by
  intro h
  have heq : ((1:ℤ):ZMod 1)=((6:ℤ):ZMod 1) := by decide
  have hh := chi2605_factor_equal_values 1 h 1 6 (by decide) (by decide) heq
  rw [chione,chisix] at hh
  norm_num at hh

/-- χ2605 has exact conductor 2605, proven by exhausting EVERY
positive proper divisor: 1,5,521. Thus Gauss Fourier identity
specializes UNCONDITIONALLY to the actual curve twisting character. -/
theorem actual_twist_character_primitive : IsPrimitive χ2605 := by
  apply (DirichletCharacter.isPrimitive_def χ2605).mpr
  have hdvd : χ2605.conductor ∣ 2605 := DirichletCharacter.conductor_dvd_level χ2605
  have hmem : χ2605.conductor ∈ Nat.divisors 2605 :=
    Nat.mem_divisors.mpr ⟨hdvd,(by norm_num)⟩
  have hdivisors : Nat.divisors 2605 = ({1,5,521,2605}:Finset ℕ) := by
    decide +kernel
  rw [hdivisors] at hmem
  simp only [Finset.mem_insert,Finset.mem_singleton] at hmem
  rcases hmem with h1|h5|h521|h2605
  · exfalso
    exact chi2605_not_factor_one (h1 ▸ DirichletCharacter.factorsThrough_conductor χ2605)
  · exfalso
    exact chi2605_not_factor_five (h5 ▸ DirichletCharacter.factorsThrough_conductor χ2605)
  · exfalso
    exact chi2605_not_factor_521 (h521 ▸ DirichletCharacter.factorsThrough_conductor χ2605)
  · exact h2605

#print axioms chi2605_factor_equal_values
#print axioms chi2605_not_factor_five
#print axioms chi2605_not_factor_521
#print axioms chi2605_not_factor_one
#print axioms actual_twist_character_primitive
end GPT6HardGZK
