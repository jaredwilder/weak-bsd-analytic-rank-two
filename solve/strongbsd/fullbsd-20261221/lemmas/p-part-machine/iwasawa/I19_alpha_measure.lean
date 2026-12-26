-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

open Finset

/-- Rung 4: the alpha-stabilized modular-symbol distribution mu_n(a) = alpha^-n (phi_n(a) - alpha^-1 phi_{n-1}(a)). -/
noncomputable def muAlpha (φ : ℕ → ℤ → ℂ) (α : ℂ) (n : ℕ) (a : ℤ) : ℂ :=
  α⁻¹ ^ n * (φ n a - α⁻¹ * φ (n - 1) a)

theorem key_of_root {α ap : ℂ} {p : ℕ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0) :
    ap * α⁻¹ - p * α⁻¹ ^ 2 = 1 := by
  field_simp
  linear_combination -hα

theorem key_of_root' {α ap : ℂ} {p : ℕ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0) :
    ap * α⁻¹ - p * α⁻¹ ^ 2 = 1 := by
  have hinv : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0
  linear_combination (-(α⁻¹) ^ 2) * hα + (-(ap * α⁻¹ - 1 - α⁻¹ * α)) * hinv

/-- Rung 4: with the rung-3 distribution relation (sum over k < p of phi_{n+1}(a + k p^n) =
a_p phi_n(a) - phi_{n-1}(a)), periodicity phi_n(a + k p^n) = phi_n(a), and alpha a root of
X^2 - a_p X + p, mu is a distribution: sum over k < p of mu_{n+1}(a + k p^n) = mu_n(a). -/
theorem muAlpha_distribution (φ : ℕ → ℤ → ℂ) {α ap : ℂ} {p : ℕ} (hα0 : α ≠ 0)
    (hα : α ^ 2 - ap * α + p = 0)
    (hper : ∀ n (a : ℤ) (k : ℕ), φ n (a + k * (p : ℤ) ^ n) = φ n a)
    (hrel : ∀ n (a : ℤ), ∑ k ∈ range p, φ (n + 1) (a + k * (p : ℤ) ^ n) = ap * φ n a - φ (n - 1) a)
    (n : ℕ) (a : ℤ) :
    ∑ k ∈ range p, muAlpha φ α (n + 1) (a + k * (p : ℤ) ^ n) = muAlpha φ α n a := by
  have key := key_of_root' hα0 hα
  have hs : ∑ k ∈ range p, (φ (n + 1) (a + k * (p : ℤ) ^ n) - α⁻¹ * φ (n + 1 - 1) (a + k * (p : ℤ) ^ n)) =
      ap * φ n a - φ (n - 1) a - p * α⁻¹ * φ n a := by
    rw [Finset.sum_sub_distrib, hrel n a]
    simp only [Nat.add_sub_cancel, hper]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [muAlpha]
  rw [← Finset.mul_sum, hs, pow_succ]
  linear_combination (α⁻¹ ^ n * φ n a) * key

#print axioms key_of_root
#print axioms key_of_root'
#print axioms muAlpha_distribution
