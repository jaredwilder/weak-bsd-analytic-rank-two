-- MACHINE-GAP: python -m oracle.sequitur attack --fearless oracle/evidence/solve-strongbsd-20261221/LC34a_fullBSD_Q.lean -> NO_KERNEL in 12 s (its Lean pool box 67428895 is deleted); fired through the Frontier Formalizer's offense_probe.py ask on the live campaign box 67380529
import Mathlib

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- alpha-stabilization with values in any K-module (K = Q_p for the p-adic L-function). -/
noncomputable def muAlphaM (φ : ℕ → ℤ → V) (α : K) (n : ℕ) (a : ℤ) : V :=
  α⁻¹ ^ n • (φ n a - α⁻¹ • φ (n - 1) a)

theorem key_of_rootK {α ap : K} {p : ℕ} (hα0 : α ≠ 0) (hα : α ^ 2 - ap * α + p = 0) :
    ap * α⁻¹ - p * α⁻¹ ^ 2 = 1 := by
  have hinv : α⁻¹ * α = 1 := inv_mul_cancel₀ hα0
  linear_combination (-(α⁻¹) ^ 2) * hα + (-(ap * α⁻¹ - 1 - α⁻¹ * α)) * hinv

/-- Rung 4 in any K-module: periodicity + the Hecke relation (with a_p in K) + alpha a root of
X^2 - a_p X + p give the distribution law for mu at every level n >= 1. -/
theorem muAlphaM_distribution (φ : ℕ → ℤ → V) {α ap : K} {p : ℕ} (hα0 : α ≠ 0)
    (hα : α ^ 2 - ap * α + p = 0)
    (hper : ∀ n (a : ℤ) (k : ℕ), φ n (a + k * (p : ℤ) ^ n) = φ n a)
    (n : ℕ) (a : ℤ)
    (hrel : ∑ k ∈ range p, φ (n + 1) (a + k * (p : ℤ) ^ n) = ap • φ n a - φ (n - 1) a) :
    ∑ k ∈ range p, muAlphaM φ α (n + 1) (a + k * (p : ℤ) ^ n) = muAlphaM φ α n a := by
  have key := key_of_rootK hα0 hα
  simp only [muAlphaM, Nat.add_sub_cancel]
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, ← Finset.smul_sum, hrel]
  simp only [hper, Finset.sum_const, Finset.card_range]
  have hX : α⁻¹ ^ (n + 1) • (ap • φ n a - φ (n - 1) a - α⁻¹ • (p • φ n a)) =
      α⁻¹ ^ n • ((α⁻¹ * ap - p * α⁻¹ ^ 2) • φ n a - α⁻¹ • φ (n - 1) a) := by
    rw [← Nat.cast_smul_eq_nsmul K]
    module
  rw [hX, show α⁻¹ * ap - p * α⁻¹ ^ 2 = 1 by linear_combination key, one_smul]

#print axioms muAlphaM_distribution
