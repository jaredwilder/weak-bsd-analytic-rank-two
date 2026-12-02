import Mathlib

/-!
# GAP-R2 exact-zero row, link 2: the modular-symbol engine, first laws (/solve 2026-12-02, Claude Opus 5.5)

Re-aim (step 6 /thinkbigger): not one more general identity beside the hard part, but the ENGINE that
certifies central values exactly: symbols {r, ∞}(f) = ∫ along the vertical ray from r. Law 1 here:
the CM quarter-shift. Any q-series supported on n ≡ 1 (mod 4) (E32's, E34's, every congruent E_n)
satisfies f(z + 1/4) = i · f(z) termwise, so every symbol on that ray picks up exactly the factor i.
-/

open Complex Real

namespace SymbolEngine

/-- e(n/4) = i for n ≡ 1 mod 4. -/
theorem exp_quarter (n : ℕ) (hn : n % 4 = 1) :
    Complex.exp (2 * π * I * n * (1 / 4)) = I := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 4 * k + 1 := ⟨n / 4, by omega⟩
  have : (2 * π * I * ((4 * k + 1 : ℕ) : ℂ) * (1 / 4)) = (k : ℂ) * (2 * π * I) + π / 2 * I := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul, Complex.exp_mul_I,
    Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  simp

/-- **Quarter-shift law** for every term of a q-series supported on n ≡ 1 (mod 4). -/
theorem term_quarter (c : ℕ → ℂ) (hc : ∀ n, n % 4 ≠ 1 → c n = 0) (z : ℂ) (n : ℕ) :
    c n * Complex.exp (2 * π * I * n * (z + 1 / 4)) = I * (c n * Complex.exp (2 * π * I * n * z)) := by
  by_cases hn : n % 4 = 1
  · have : 2 * π * I * n * (z + 1 / 4) = 2 * π * I * n * z + 2 * π * I * n * (1 / 4) := by ring
    rw [this, Complex.exp_add, exp_quarter n hn]; ring
  · rw [hc n hn]; ring

/-- **Quarter-shift law for the series**: f(z + 1/4) = i f(z). -/
theorem series_quarter (c : ℕ → ℂ) (hc : ∀ n, n % 4 ≠ 1 → c n = 0) (z : ℂ) :
    ∑' n : ℕ, c n * Complex.exp (2 * π * I * n * (z + 1 / 4)) =
      I * ∑' n : ℕ, c n * Complex.exp (2 * π * I * n * z) := by
  simp_rw [term_quarter c hc z]
  exact tsum_mul_left

end SymbolEngine

#print axioms SymbolEngine.exp_quarter
#print axioms SymbolEngine.series_quarter

-- engine prerequisites present in this Mathlib?
#check @CuspForm
#check @CongruenceSubgroup.Gamma0
#check @jacobiTheta₂_functional_equation
#check @Complex.integral_boundary_rect_eq_zero_of_differentiableOn
