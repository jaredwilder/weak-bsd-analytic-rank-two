import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
namespace Campaign2
open Complex
theorem prime_power_convolution (A Q : ArithmeticFunction ℂ) (p k : ℕ) (hp : p.Prime) :
    (Q*A) (p^k) = ∑ i ∈ Finset.range (k+1), Q (p^i)*A (p^(k-i)) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y ↦ Q x * A y),
    Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ k := by simpa using Finset.mem_range.mp hi
  have he : p^k / p^i = p^(k-i) := by
    calc p^k / p^i = (p^i * p^(k-i)) / p^i := by rw [← pow_add, Nat.add_sub_of_le hi']
      _ = p^(k-i) := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  rw [he]
#print axioms prime_power_convolution

theorem quadratic_local_clear (A Q : ArithmeticFunction ℂ)
    (p : ℕ) (hp : p.Prime) (a b : ℂ)
    (hA0 : A 1 = 1) (hA1 : A p = a)
    (hrec : ∀ k : ℕ, A (p^(k+2)) = a*A (p^(k+1))-b*A (p^k))
    (hQ0 : Q 1 = 1) (hQ1 : Q p = -a) (hQ2 : Q (p^2) = b)
    (hQhigh : ∀ k : ℕ, 3 ≤ k → Q (p^k) = 0) :
    ∀ k : ℕ, (Q*A) (p^k) = if k=0 then 1 else 0 := by
  intro k
  rw [prime_power_convolution A Q p k hp]
  match k with
  | 0 => simp [hA0,hQ0]
  | 1 => simp [Finset.sum_range_succ,hA0,hA1,hQ0,hQ1]
  | k+2 =>
    rw [show k+2+1 = k+3 by omega]
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ i ∈ Finset.range k,
        Q (p^(i+1+1+1))*A (p^(k+2-(i+1+1+1)))) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hQhigh _ (by omega),zero_mul]
    rw [hz]
    simp only [pow_zero,pow_one,hQ0,hQ1,hQ2,one_mul,zero_add]
    have h1 : k+2-1 = k+1 := by omega
    have h2 : k+2-(1+1) = k := by omega
    simp [h1,h2,hrec k]
    <;> ring

theorem same_recurrence_prime_powers (A B : ArithmeticFunction ℂ)
    (p : ℕ) (a b : ℂ)
    (hA0 : A 1 = 1) (hB0 : B 1 = 1)
    (hA1 : A p = a) (hB1 : B p = a)
    (hA : ∀ k : ℕ, A (p^(k+2)) = a*A (p^(k+1))-b*A (p^k))
    (hB : ∀ k : ℕ, B (p^(k+2)) = a*B (p^(k+1))-b*B (p^k)) :
    ∀ k, A (p^k) = B (p^k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [hA0,hB0]
    | 1 => simp [hA1,hB1]
    | k+2 => rw [hA k,hB k,ih (k+1) (by omega),ih k (by omega)]

#print axioms quadratic_local_clear
#print axioms same_recurrence_prime_powers
end Campaign2
