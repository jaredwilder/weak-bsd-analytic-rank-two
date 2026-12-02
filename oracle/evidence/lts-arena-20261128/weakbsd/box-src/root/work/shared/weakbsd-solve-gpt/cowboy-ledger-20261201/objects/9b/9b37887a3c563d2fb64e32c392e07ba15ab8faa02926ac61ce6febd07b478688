import Mathlib
open Real MeasureTheory Set

/-! /solve (third BSD session) step 3 (/jspace round 2): THE FOLD. For a function with h(1/x) = x²·h(x)
on (0,∞) (what f·log satisfies for a self-dual ε = -1 weight-2 kernel), the integral over (0,1] equals the
integral over (1,∞). So Λ'(1) = 2∫₁^∞ F·log, and pointwise positivity near x = 1 is NOT needed:
a certified positive number for ∫₁^∞ F·log suffices. -/

theorem fold_Ioc_eq_Ioi {h : ℝ → ℝ} (hfe : ∀ x, 0 < x → h x⁻¹ = x ^ 2 * h x) :
    ∫ x in Ioc (0 : ℝ) 1, h x = ∫ x in Ioi (1 : ℝ), h x := by
  have hsub := integral_comp_rpow_Ioi ((Ioc (0 : ℝ) 1).indicator h) (p := -1) (by norm_num)
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self] at hsub
  have hR : ∫ x in Ioi (0 : ℝ), (Ici (1 : ℝ)).indicator h x = ∫ x in Ioi (1 : ℝ), h x := by
    have hs : Ici (1 : ℝ) ∩ Ioi 0 = Ici 1 := by
      ext y; simp only [mem_inter_iff, mem_Ici, mem_Ioi]
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, lt_of_lt_of_le one_pos h⟩
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hs,
      integral_Ici_eq_integral_Ioi]
  rw [← hsub, ← hR]
  · refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := hx
    have hm1 : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, rpow_neg hx0.le]; norm_cast
    rw [rpow_neg_one, hm1]
    by_cases h1 : 1 ≤ x
    · have hin : x⁻¹ ∈ Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr hx0, inv_le_one_of_one_le₀ h1⟩
      rw [indicator_of_mem hin, indicator_of_mem (mem_Ici.mpr h1), hfe x hx0, smul_eq_mul]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
      simp
    · push_neg at h1
      have hout : x⁻¹ ∉ Ioc (0 : ℝ) 1 := fun ⟨_, h2⟩ => by
        have := (one_lt_inv₀ hx0).mpr h1; linarith
      rw [indicator_of_notMem hout, indicator_of_notMem (by simpa using h1)]; simp

/-- Λ'(1) = 2∫₁^∞ h: the whole-line integral is twice the tail. -/
theorem fold_total {h : ℝ → ℝ} (hfe : ∀ x, 0 < x → h x⁻¹ = x ^ 2 * h x)
    (hint : IntegrableOn h (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), h x = 2 * ∫ x in Ioi (1 : ℝ), h x := by
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one)),
    fold_Ioc_eq_Ioi hfe]
  ring
