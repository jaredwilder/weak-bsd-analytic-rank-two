import Mathlib

/-- Shot 3 (1) conclusion, positivity: for a prime l and Hasse |a| <= 2 sqrt l, 0 < 1 + l - a. -/
theorem one_add_sub_pos_of_hasse {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℤ}
    (hH : |(a : ℝ)| ≤ 2 * Real.sqrt ℓ) : 0 < 1 + (ℓ : ℤ) - a := by
  have hl : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by linarith)
  have hs1 : 1 < Real.sqrt ℓ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have ha : (a : ℝ) ≤ 2 * Real.sqrt ℓ := le_trans (le_abs_self _) hH
  have key : (0 : ℝ) < 1 + ℓ - a := by nlinarith [sq_nonneg (Real.sqrt ℓ - 1)]
  exact_mod_cast key

/-- Shot 3 (1) conclusion: (1 + l - a) P0 = 0 with Hasse forces P0 torsion (no Manin-Drinfeld). -/
theorem cusp_image_torsion {G : Type*} [AddCommGroup G] {P : G} {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℤ}
    (hH : |(a : ℝ)| ≤ 2 * Real.sqrt ℓ) (hP : (1 + (ℓ : ℤ) - a) • P = 0) : IsOfFinAddOrder P := by
  have hpos := one_add_sub_pos_of_hasse hℓ hH
  refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨(1 + (ℓ : ℤ) - a).toNat, by omega, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg hpos.le]
  exact hP

#print axioms one_add_sub_pos_of_hasse
#print axioms cusp_image_torsion
