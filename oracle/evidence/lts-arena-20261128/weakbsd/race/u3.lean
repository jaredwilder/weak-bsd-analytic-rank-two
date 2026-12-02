import FormalConjectures.Millennium.BSD
/-! /solve#2 step 8 (/thinkbigger): two-regime positivity for L(E32,1) ≠ 0. Dual half:
cosKernel 0 y - cosKernel (1/2) y = Σ_n (1 - (-1)^n) e^{-π n² y} > 0 for every y > 0. -/
open HurwitzZeta

lemma phase_half (n : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑n) = ((-1 : ℝ) ^ n : ℝ) := by
  rw [show 2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) = n * (↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast; rfl

theorem cos_diff_hasSum {y : ℝ} (hy : 0 < y) :
    HasSum (fun n : ℤ => (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y))
      (cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by
  rw [← Complex.hasSum_ofReal]
  have := (hasSum_int_cosKernel 0 hy).sub (hasSum_int_cosKernel (1 / 2) hy)
  have hf : (fun n : ℤ => (((1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) : ℝ) : ℂ)) =
      fun b : ℤ => Complex.exp (2 * ↑Real.pi * Complex.I * ((0 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) -
        Complex.exp (2 * ↑Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * ↑b) * ↑(Real.exp (-Real.pi * ↑b ^ 2 * y)) := by
    funext n
    rw [phase_half]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
    push_cast; ring
  have hv : (((cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) : ℝ) : ℂ) =
      ↑(cosKernel ((0 : ℝ) : UnitAddCircle) y) - ↑(cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y) := by push_cast; rfl
  rw [hf, hv]; exact this

theorem cos_diff_pos {y : ℝ} (hy : 0 < y) :
    0 < cosKernel ((0 : ℝ) : UnitAddCircle) y - cosKernel ((1 / 2 : ℝ) : UnitAddCircle) y := by
  have h := cos_diff_hasSum hy
  have hnn : ∀ n : ℤ, 0 ≤ (1 - (-1 : ℝ) ^ n) * Real.exp (-Real.pi * n ^ 2 * y) := by
    intro n
    apply mul_nonneg _ (Real.exp_pos _).le
    rcases Int.even_or_odd n with he | ho
    · rw [he.neg_one_zpow]; norm_num
    · rw [ho.neg_one_zpow]; norm_num
  have h1 : 0 < (1 - (-1 : ℝ) ^ (1 : ℤ)) * Real.exp (-Real.pi * ((1 : ℤ) : ℝ) ^ 2 * y) := by
    apply mul_pos _ (Real.exp_pos _); norm_num
  rw [← h.tsum_eq]
  exact h1.trans_le (h.summable.le_tsum 1 (fun n _ => hnn n))

/-! /solve#2 step 9 (/jspace): the θ₄ factor of the E32 kernel is positive for EVERY x > 0, via the even functional
equation and cos_diff_pos (no triple product, no tail bound). -/
theorem even_diff_pos {x : ℝ} (hx : 0 < x) :
    0 < evenKernel ((0 : ℝ) : UnitAddCircle) x - evenKernel ((1 / 2 : ℝ) : UnitAddCircle) x := by
  rw [evenKernel_functional_equation, evenKernel_functional_equation, ← mul_sub]
  exact mul_pos (by positivity) (cos_diff_pos (by positivity))

/-- odd symmetry: the second lattice's odd factor is minus the first's. -/
theorem oddKernel_neg_quarter (x : ℝ) :
    oddKernel ((-(1 / 4) : ℝ) : UnitAddCircle) x = - oddKernel ((1 / 4 : ℝ) : UnitAddCircle) x := by
  have := oddKernel_neg ((1 / 4 : ℝ) : UnitAddCircle) x
  simpa using this
