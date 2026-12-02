import E2605ActualFourier
import KolyvaginPrime11And23
import E13D
import Mathlib
/-!
This is the generic prime-ℓ Euler factor of the *actual* E2605
elliptic L-series for EVERY ℓ≡3 mod4 with ℓ∤2605, specialized later
to Kolyvagin-compatible ℓ11 and ℓ23. No numerical Fourier table.
-/
namespace GPT6OddPrimeDivision
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem actual_twist_character_inert_prime_square_one
    (p:ℕ) (hcop:Nat.Coprime p 2605) :
  (χ2605 (p:ZMod 2605))^2=1 := by
  have hu : IsUnit (p:ZMod 2605) :=
    (ZMod.isUnit_iff_coprime p 2605).mpr hcop
  have hh := congrArg (fun c:DirichletCharacter ℂ 2605 => c (p:ZMod 2605))
    actual_twist_character_square_one
  rw [pow_two,MulChar.mul_apply,MulChar.one_apply hu] at hh
  simpa only [pow_two] using hh

private theorem χp_even_power (p:ℕ) (hcop:Nat.Coprime p 2605) (j:ℕ) :
   χ2605 ((p^(2*j):ℕ):ZMod 2605)=1 := by
  simp only [Nat.cast_pow,map_pow,pow_mul]
  change (χ2605 (p:ZMod 2605)^2)^j=1
  rw [actual_twist_character_inert_prime_square_one p hcop,one_pow]

/-- Genuine original E2605 coefficient at every even prime power
of ANY good prime p≡3 mod4. -/
theorem true_E2605_inert_even_prime_power (p j:ℕ)
    (hp:Nat.Prime p) (hp3:p%4=3) (hcop:Nat.Coprime p 2605) :
  ((FearlessSquarefreeAnalytic.W 2605).LFunction (p^(2*j)):ℂ)=
     (-(p:ℂ))^j := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [actual_E2605_LFunction_coeff_is_quadratic_twist,
      E32_LFunction_eq_hc, (hc_inert_pow hp3 j).1,
      χp_even_power p hcop j,one_mul]
  norm_num

/-- Genuine original E2605 coefficient at every odd prime power
of ANY good p≡3 mod4. -/
theorem true_E2605_inert_odd_prime_power (p j:ℕ)
    (hp:Nat.Prime p) (hp3:p%4=3) :
   ((FearlessSquarefreeAnalytic.W 2605).LFunction (p^(2*j+1)):ℂ)=0 := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [actual_E2605_LFunction_coeff_is_quadratic_twist,
      E32_LFunction_eq_hc, (hc_inert_pow hp3 j).2,
      Int.cast_zero,mul_zero]

/-- At every such prime, the actual elliptic Euler factor is exactly
1/(1+p T²), i.e. a(p^(j+2))=-p*a(p^j). -/
theorem true_E2605_inert_local_euler_recursion (p j:ℕ)
    (hp:Nat.Prime p) (hp3:p%4=3) (hcop:Nat.Coprime p 2605) :
   ((FearlessSquarefreeAnalytic.W 2605).LFunction (p^(j+2)):ℂ) =
   -(p:ℂ) * ((FearlessSquarefreeAnalytic.W 2605).LFunction (p^j):ℂ) := by
  rcases Nat.mod_two_eq_zero_or_one j with h0|h1
  · obtain ⟨k,hk⟩ : ∃ k:ℕ,j=2*k := ⟨j/2,by omega⟩
    subst j
    rw [show 2*k+2=2*(k+1) by omega,
      true_E2605_inert_even_prime_power p (k+1) hp hp3 hcop,
      true_E2605_inert_even_prime_power p k hp hp3 hcop]
    ring
  · obtain ⟨k,hk⟩ : ∃ k:ℕ,j=2*k+1 := ⟨j/2,by omega⟩
    subst j
    rw [show 2*k+1+2=2*(k+1)+1 by ring,
      true_E2605_inert_odd_prime_power p (k+1) hp hp3,
      true_E2605_inert_odd_prime_power p k hp hp3,mul_zero]

#print axioms true_E2605_inert_even_prime_power
#print axioms true_E2605_inert_odd_prime_power
#print axioms true_E2605_inert_local_euler_recursion
end GPT6OddPrimeDivision
