import Hecke7CMRelations
import Mathlib
/-!
This is the actual p=7 Euler factor for the rank-three curve E2605:
the prime 7 is inert for its CM parent E1 and coprime to 2605.
Thus a_7=0, a_{7^(2j)}=(-7)^j, a_{7^(2j+1)}=0.
All identities are about the ORIGINAL WeierstrassCurve.LFunction,
not only a proxy Gaussian theta series. The local Hecke recursion
is derived from genuine kernel-certified CM coefficients.
-/
namespace GPT6HardTrace
open Complex GPT6HardGZK
set_option maxHeartbeats 100000000
set_option maxRecDepth 20000

private theorem h7prime : Nat.Prime 7 := by norm_num
private instance : Fact (Nat.Prime 7) := ⟨h7prime⟩

/-- The actual Legendre-Jacobi quadratic character satisfies
χ2605(7)^2=1, with 7 a unit modulo 2605. -/
theorem actual_twist_character_seven_square_one :
  (χ2605 (7:ZMod 2605))^2=1 := by
  have hu : IsUnit (7:ZMod 2605) :=
    (ZMod.isUnit_iff_coprime 7 2605).mpr (by decide)
  have hh := congrArg (fun c:DirichletCharacter ℂ 2605 => c (7:ZMod 2605))
    actual_twist_character_square_one
  rw [pow_two,MulChar.mul_apply,MulChar.one_apply hu] at hh
  simpa only [pow_two] using hh

private theorem χ7_even_power (j:ℕ) :
  χ2605 ((7^(2*j):ℕ):ZMod 2605)=1 := by
  simp only [Nat.cast_pow,map_pow,pow_mul]
  change (χ2605 (7:ZMod 2605)^2)^j=1
  rw [actual_twist_character_seven_square_one,one_pow]

/-- Actual original E2605 coefficient at EVERY 7^even. -/
theorem actual_E2605_seven_even_prime_power (j:ℕ) :
  ((FearlessSquarefreeAnalytic.W 2605).LFunction (7^(2*j)):ℂ) =
     (-7:ℂ)^j := by
  rw [actual_E2605_LFunction_coeff_is_quadratic_twist,
      E32_LFunction_eq_hc, (hc_inert_pow (p:=7) (by decide) j).1,
      χ7_even_power,one_mul]
  norm_num

/-- Actual original E2605 coefficient at EVERY 7^odd. -/
theorem actual_E2605_seven_odd_prime_power (j:ℕ) :
  ((FearlessSquarefreeAnalytic.W 2605).LFunction (7^(2*j+1)):ℂ) =0 := by
  rw [actual_E2605_LFunction_coeff_is_quadratic_twist,
      E32_LFunction_eq_hc, (hc_inert_pow (p:=7) (by decide) j).2,
      Int.cast_zero,mul_zero]

/-- The authentic local Euler factor is exactly 1/(1+7 T²), i.e.
THE SECOND-ORDER INERT-7 HECKE RECURRENCE on every prime-power index. -/
theorem actual_E2605_seven_local_euler_recursion (j:ℕ) :
  ((FearlessSquarefreeAnalytic.W 2605).LFunction (7^(j+2)):ℂ) =
   -7 * ((FearlessSquarefreeAnalytic.W 2605).LFunction (7^j):ℂ) := by
  rcases Nat.mod_two_eq_zero_or_one j with h0|h1
  · obtain ⟨k,hk⟩ : ∃ k:ℕ, j=2*k :=
      ⟨j/2, by omega⟩
    subst j
    rw [show 2*k+2=2*(k+1) by omega,
      actual_E2605_seven_even_prime_power (k+1),
      actual_E2605_seven_even_prime_power k]
    ring
  · obtain ⟨k,hk⟩ : ∃ k:ℕ,j=2*k+1 :=
      ⟨j/2, by omega⟩
    subst j
    rw [show 2*k+1+2=2*(k+1)+1 by ring,
      actual_E2605_seven_odd_prime_power,
      actual_E2605_seven_odd_prime_power,mul_zero]

#print axioms actual_twist_character_seven_square_one
#print axioms actual_E2605_seven_even_prime_power
#print axioms actual_E2605_seven_odd_prime_power
#print axioms actual_E2605_seven_local_euler_recursion
end GPT6HardTrace
