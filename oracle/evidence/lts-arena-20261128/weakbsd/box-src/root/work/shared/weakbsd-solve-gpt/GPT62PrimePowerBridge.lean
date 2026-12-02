import Mathlib
/-! Multiplicative Euler coefficient functions are determined by prime powers. -/
namespace GPT62PrimePowerBridge

theorem eq_of_prime_power_eq
    (f g : ArithmeticFunction ℂ)
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (hpow : ∀ (p k : ℕ), p.Prime → f (p ^ k) = g (p ^ k)) :
    f = g := by
  apply ArithmeticFunction.ext
  intro n
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
      exact hpow p k hp
  | coprime a b ha hb hcop haeq hbeq =>
      rw [hf.map_mul_of_coprime hcop, hg.map_mul_of_coprime hcop,
        haeq, hbeq]

#print axioms eq_of_prime_power_eq
end GPT62PrimePowerBridge
