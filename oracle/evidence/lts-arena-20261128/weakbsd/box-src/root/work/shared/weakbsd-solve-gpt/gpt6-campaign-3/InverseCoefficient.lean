import InverseDivisorBound
import Mathlib
/-!
SOLVE campaign: a previously missing analytic/Euler bridge.
For any normalized arithmetic function A with |A(n)|≤n²,
the Dirichlet-convolution inverse has |I(n)|≤n⁴.
The proof is strong induction, and the KEY contraction is
sum over nontrivial inverse-square divisor complements <1.
Consequently the inverse Dirichlet series absolutely converges
on Re(s)>5 (proved in the companion module).
-/
namespace GPT6Campaign3
open Complex
open scoped BigOperators

theorem normalized_dirichlet_inverse_coeff_bound
    (A : ArithmeticFunction ℂ) (h1 : A 1 = 1)
    (hA : ∀ n : ℕ, ‖A n‖ ≤ (n:ℝ)^2) :
    ∃ (I : ArithmeticFunction ℂ),
      A * I = 1 ∧ ∀ n : ℕ, ‖I n‖ ≤ (n:ℝ)^4 := by
  letI : Invertible (A 1) := invertibleOfNonzero (by rw [h1]; norm_num)
  let I : ArithmeticFunction ℂ := ArithmeticFunction.dirichletInverse A
    (inferInstance : Invertible (A 1))
  have hprod : A * I = 1 :=
    ArithmeticFunction.self_mul_dirichletInverse A (inferInstance : Invertible (A 1))
  refine ⟨I,hprod,?_⟩
  have hinv : ⅟(A 1) = (1:ℂ) := by
    rw [invOf_eq_inv,h1,inv_one]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn0 : n = 0
      · subst n
        simp [I]
      by_cases hn1 : n = 1
      · subst n
        simp [I,ArithmeticFunction.dirichletInverse, h1, invOf_eq_inv]
      have hn2 : 2 ≤ n := by omega
      have hrec : I n =
          -∑ d ∈ n.properDivisors, A (n/d) * I d := by
        change ArithmeticFunction.dirichletInverseFun A _ n = _
        rw [ArithmeticFunction.dirichletInverseFun_apply_ne A _ hn0 hn1,
          hinv]
        simp only [neg_one_mul]
        rfl
      have hle (d : ℕ) (hd : d ∈ n.properDivisors) :
          ‖A (n/d) * I d‖ ≤
            (n:ℝ)^4 * ((1:ℝ)/((n/d:ℕ):ℝ)^2) := by
        have hdiv : d ∣ n := (Nat.mem_properDivisors.mp hd).1
        have hlt : d < n := (Nat.mem_properDivisors.mp hd).2
        have hpos : 0 < n/d := lt_trans (by omega : 0 < 1)
          (Nat.one_lt_div_of_mem_properDivisors hd)
        have hEq : ((n/d:ℕ):ℝ)*(d:ℝ) = (n:ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdiv
        have hm : ((n/d:ℕ):ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
        calc
          ‖A (n/d) * I d‖ = ‖A (n/d)‖ * ‖I d‖ := norm_mul ..
          _ ≤ ((n/d:ℕ):ℝ)^2 * (d:ℝ)^4 :=
            mul_le_mul (hA _) (ih d hlt) (norm_nonneg _) (sq_nonneg _)
          _ = (n:ℝ)^4 * ((1:ℝ)/((n/d:ℕ):ℝ)^2) := by
            rw [←hEq]
            field_simp
      have hsum : ‖I n‖ ≤ (n:ℝ)^4 *
          (∑ d ∈ n.properDivisors, (1:ℝ)/((n/d:ℕ):ℝ)^2) := by
        calc
          ‖I n‖ = ‖∑ d ∈ n.properDivisors, A (n/d) * I d‖ := by rw [hrec,norm_neg]
          _ ≤ ∑ d ∈ n.properDivisors, ‖A (n/d) * I d‖ :=
            norm_sum_le _ _
          _ ≤ ∑ d ∈ n.properDivisors,
                (n:ℝ)^4 * ((1:ℝ)/((n/d:ℕ):ℝ)^2) := by
            apply Finset.sum_le_sum
            intro d hd
            exact hle d hd
          _ = (n:ℝ)^4 *
                (∑ d ∈ n.properDivisors, (1:ℝ)/((n/d:ℕ):ℝ)^2) := by
            rw [Finset.mul_sum]
      have hnpos : 0 < (n:ℝ)^4 := by
        have hnpos' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
        positivity
      have hs := divisor_complement_inverse_square_sum_lt_one n hn2
      exact hsum.trans (le_of_lt (by nlinarith [mul_lt_mul_of_pos_left hs hnpos]))

#print axioms normalized_dirichlet_inverse_coeff_bound
end GPT6Campaign3
