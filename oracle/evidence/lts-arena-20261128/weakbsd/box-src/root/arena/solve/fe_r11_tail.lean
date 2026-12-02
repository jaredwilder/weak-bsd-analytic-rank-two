
/- /kbk process r11: the family FE from the COEFFICIENT-LEVEL dual identity (numerically exact, 0 mismatches for
m ≤ 400 at n = 5, 13: coef_check.py). Real proof: blockF_inv + the two regrouped q-series + cG = -M·cF. -/
theorem fam_FE_of_coeff (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℤ) (N : ℕ) (M : ℝ) (cF cG : ℕ → ℂ)
    (hF : ∀ x : ℝ, 0 < x → blockF S w N (M * x) = ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)))
    (hG : ∀ x : ℝ, 0 < x → blockG S w N x = ∑' m : ℕ, cG m * Real.exp (-(Real.pi * m * x)))
    (hc : ∀ m, cG m = -(M : ℂ) * cF m) {x : ℝ} (hx : 0 < x) :
    blockF S w N (1 / x) = -((M : ℂ) * (x : ℂ) ^ 2) * blockF S w N (M * x) := by
  rw [blockF_inv S w N hx, hG x hx, hF x hx]
  simp_rw [hc]
  have h2 : ((x ^ (2 : ℝ) : ℝ) : ℂ) = (x : ℂ) ^ 2 := by rw [Real.rpow_two]; push_cast; ring
  rw [h2]
  have : ∑' m : ℕ, -(M : ℂ) * cF m * Real.exp (-(Real.pi * m * x)) =
      -(M : ℂ) * ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x)) := by
    rw [← tsum_mul_left]; congr 1; funext m; ring
  rw [this]; ring

/-- GAP R (per n): regrouping the CLEAN lattice expansions (blockF_lattice, blockG_lattice) by m = X²+Y² into
    q-series, and the coefficient identity cG(m) = -M·cF(m) for the explicit family kernel. -/
theorem fam_coeff_dual (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) :
    ∃ cF cG : ℕ → ℂ,
      (∀ x : ℝ, 0 < x → blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) =
        ∑' m : ℕ, cF m * Real.exp (-(Real.pi * m * x))) ∧
      (∀ x : ℝ, 0 < x → blockG (famS n) (famW n) (4 * n) x = ∑' m : ℕ, cG m * Real.exp (-(Real.pi * m * x))) ∧
      (∀ m, cG m = -((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * cF m) := by
  sorry

/-- **THE FAMILY KERNEL FE**, routed through the coefficient identity. OPEN only at fam_coeff_dual. -/
theorem fam_kernel_FE' (n : ℕ) (hn : n.Prime ∧ n % 8 = 5) {x : ℝ} (hx : 0 < x) :
    blockF (famS n) (famW n) (4 * n) (1 / x) =
      -(((2 * ((4 * n : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (x : ℂ) ^ 2) *
        blockF (famS n) (famW n) (4 * n) ((2 * ((4 * n : ℕ) : ℝ) ^ 2) * x) := by
  obtain ⟨cF, cG, hF, hG, hc⟩ := fam_coeff_dual n hn
  exact fam_FE_of_coeff (famS n) (famW n) (4 * n) _ cF cG hF hG hc hx

#print axioms fam_FE_of_coeff
#print axioms fam_kernel_FE'
