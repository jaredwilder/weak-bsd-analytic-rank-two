import Mathlib
/-! /solve run 6 step 13 kbk round 1: for an FE pair with f₀ = g₀ = 0, Λ IS the Mellin transform of f
(f_modif differs from f only at x = 1, a null set). -/
open MeasureTheory Set

theorem WeakFEPair.Λ_eq_mellin_of_zero (P : WeakFEPair ℂ) (h0 : P.f₀ = 0) (hg : P.g₀ = 0) (s : ℂ) :
    P.Λ s = mellin P.f s := by
  have hΛ : P.Λ s = P.Λ₀ s := by simp [WeakFEPair.Λ, h0, hg]
  rw [hΛ]
  unfold WeakFEPair.Λ₀ mellin
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  have hnull : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
    simpa using (Set.countable_singleton (1 : ℝ)).ae_notMem volume
  filter_upwards [hnull] with x hx1 hx0
  congr 1
  simp only [WeakFEPair.f_modif, h0, hg, sub_zero, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne hx1 with h | h
  · rw [indicator_of_notMem (by simp; linarith), indicator_of_mem (by exact ⟨hx0, h⟩)]; simp
  · rw [indicator_of_mem (by exact h), indicator_of_notMem (by simp; intro _; linarith)]; simp
