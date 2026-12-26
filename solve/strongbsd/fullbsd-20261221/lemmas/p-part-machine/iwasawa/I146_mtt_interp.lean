import Mathlib

/-! The Mazur-Tate-Teitelbaum p-stabilized distribution of a weight-2 modular symbol and its value at the
trivial character. lam : Q -> K is a T_p-eigen modular symbol (period 1, Hecke relation
sum_{j<p} lam((x+j)/p) + lam(p x) = a_p lam(x)), alpha a unit root of X^2 - a_p X + p. Then
mu(x, n) = alpha^-n lam(x) - alpha^-(n+1) lam(p x) is a distribution on Z_p and its mass on Z_p^x is
(1 - 1/alpha)^2 lam(0): the interpolation L_p(E, 0) = (1 - 1/alpha)^2 L(E,1)/Omega (lam(0) = L(E,1)/Omega). -/

section MTT
variable {K : Type*} [Field K] (p : ℕ) (lam : ℚ → K) (α : K)

/-- the p-stabilized measure of the ball x + p^n Z_p (x = a/p^n). -/
def mtt (x : ℚ) (n : ℕ) : K := (α⁻¹) ^ n * lam x - (α⁻¹) ^ (n + 1) * lam ((p : ℚ) * x)

theorem key_inv (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p) :
    α⁻¹ * ap - (α⁻¹) ^ 2 * p = 1 := by
  have hinv : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0
  linear_combination (-((α⁻¹) ^ 2)) * hα + (α⁻¹ * α + 1 - α⁻¹ * ap) * hinv

/-- **the MTT distribution relation**: the p balls of level n+1 inside x + p^n Z_p have total mass mu(x, n). -/
theorem mtt_distribution [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x))
    (x : ℚ) (n : ℕ) :
    ∑ j ∈ Finset.range p, mtt p lam α ((x + j) / p) (n + 1) = mtt p lam α x n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpx : ∀ j : ℕ, (p : ℚ) * ((x + j) / p) = x + j := fun j => by field_simp
  have hj : ∀ j : ℕ, lam (x + j) = lam x := by
    intro j
    induction j with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc, hper, ih]
  have hsum : ∑ j ∈ Finset.range p, lam (x + j) = (p : K) * lam x := by
    simp [hj, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [mtt, hpx]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hT, hsum]
  have key := key_inv p α ap hα0 hα
  linear_combination ((α⁻¹) ^ n * lam x) * key

/-- **the interpolation at the trivial character**: the mass of Z_p^x = Z_p minus pZ_p is (1 - 1/alpha)^2 lam(0). -/
theorem mtt_units_mass : mtt p lam α 0 0 - mtt p lam α 0 1 = (1 - α⁻¹) ^ 2 * lam 0 := by
  simp only [mtt, mul_zero]
  ring

/-- the same mass as the sum over the p-1 unit balls a/p + pZ_p, a = 1..p-1. -/
theorem mtt_units_sum [Fact p.Prime] (ap : K) (hα0 : α ≠ 0) (hα : α ^ 2 = ap * α - p)
    (hper : ∀ x : ℚ, lam (x + 1) = lam x)
    (hT : ∀ x : ℚ, ∑ j ∈ Finset.range p, lam ((x + j) / p) = ap * lam x - lam ((p : ℚ) * x)) :
    ∑ j ∈ Finset.Ico 1 p, mtt p lam α ((j : ℚ) / p) 1 = (1 - α⁻¹) ^ 2 * lam 0 := by
  have hd := mtt_distribution p lam α ap hα0 hα hper hT 0 0
  have hp1 : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp1] at hd
  simp only [zero_add, Nat.cast_zero, zero_div] at hd
  rw [← mtt_units_mass p lam α, ← hd]
  ring

end MTT

#print axioms mtt_distribution
#print axioms mtt_units_mass
#print axioms mtt_units_sum
