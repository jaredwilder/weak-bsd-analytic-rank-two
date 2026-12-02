import Mathlib
/-!
SOLVE campaign: a key *arithmetic* majorant needed to make the
Dirichlet inverse absolutely summable on a fixed half-plane.
For every n>=2, the sum of inverse squares over nontrivial
divisor complements is <1, by the exact zeta(2) identity.
-/
namespace GPT6Campaign3
open scoped BigOperators

theorem divisor_complement_inverse_square_sum_lt_one
    (n : ℕ) (hn : 2 ≤ n) :
    (∑ d ∈ n.properDivisors, (1:ℝ)/((n/d:ℕ):ℝ)^2) < 1 := by
  let g : ℕ → ℝ := fun k => 1/(k:ℝ)^2
  have hn0 : n ≠ 0 := by omega
  have hnp : 0 < n := by omega
  have hdiv :
      (∑ d ∈ n.properDivisors, g (n/d)) =
      (∑ d ∈ n.divisors, g d) - 1 := by
    have hsplit : (∑ d ∈ n.divisors, g (n/d)) =
        1 + ∑ d ∈ n.properDivisors, g (n/d) := by
      rw [← Nat.insert_self_properDivisors hn0]
      rw [Finset.sum_insert Nat.self_notMem_properDivisors]
      simp [g, Nat.div_self hnp]
    rw [Nat.sum_div_divisors n g] at hsplit
    linarith
  have hsum : Summable g := by
    exact hasSum_zeta_two.summable
  have hbound : (∑ d ∈ n.divisors, g d) ≤ Real.pi^2/6 := by
    have h := hsum.sum_le_tsum n.divisors
      (fun i hi => by dsimp [g]; positivity)
    rw [hasSum_zeta_two.tsum_eq] at h
    exact h
  have hsmall : Real.pi^2/6 - 1 < 1 := by
    have hh : Real.pi^2 < (3.15:ℝ)^2 := by
      gcongr
      exact Real.pi_lt_d2
    nlinarith
  change (∑ d ∈ n.properDivisors, g (n/d)) < 1
  rw [hdiv]
  exact lt_of_le_of_lt (by linarith [hbound]) hsmall

#print axioms divisor_complement_inverse_square_sum_lt_one
end GPT6Campaign3
