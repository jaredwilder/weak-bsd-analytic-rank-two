import Mathlib

/-!
# THE theta-eta wall, reduced to two classical one-variable identities (/solve#2 step 5, Claude Opus 5.5)

f32 = η(4z)²η(8z)² = η(4z)³ · (η(8z)²/η(4z)).  With
  (J) Jacobi:  η(w)³        = Σ_m (−1)^m (2m+1) e(w(2m+1)²/8)
  (G) Gauss:   η(2w)²/η(w)  = Σ_k e(w(2k+1)²/8)
at w = 4z, the product is the Gaussian theta double sum
  f32(z) = Σ_{m,k} (−1)^m (2m+1) e(z((2m+1)² + (2k+1)²)/2),
whose coefficients equal a_n(E32) (numerically pinned: 0 mismatches to n = 3000 against PARI ellan,
sign-flipped control 348 mismatches). Summability is PROVED here; (J) and (G) are the named inputs.
-/

open Complex ModularForm
open scoped Real

namespace ThetaEta

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

noncomputable def tJ (z : ℂ) (m : ℕ) : ℂ :=
  ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * z * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 2))
noncomputable def tG (z : ℂ) (k : ℕ) : ℂ :=
  cexp (2 * π * I * z * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 2))

theorem norm_e (z : ℂ) (n : ℕ) :
    ‖cexp (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2))‖ = Real.exp (-π * z.im) ^ (n ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  have : (2 * π * I * z * (((n : ℕ) : ℂ) ^ 2 / 2)) = (π * (n : ℝ) ^ 2 : ℝ) * (I * z) := by
    push_cast; ring
  rw [this, Complex.re_ofReal_mul]
  simp [Complex.mul_re]
  push_cast; ring

theorem r_lt (z : ℂ) (hz : 0 < z.im) : Real.exp (-π * z.im) < 1 := by
  rw [Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

theorem pow_sq_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (m : ℕ) : r ^ ((2 * m + 1) ^ 2) ≤ r ^ m :=
  pow_le_pow_of_le_one h0 h1 (by nlinarith)

theorem summable_tG (z : ℂ) (hz : 0 < z.im) : Summable (fun k => ‖tG z k‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (summable_geometric_of_lt_one h0 h1)
  rw [tG, norm_e]; exact pow_sq_le r h0 h1.le k

theorem summable_tJ (z : ℂ) (hz : 0 < z.im) : Summable (fun m => ‖tJ z m‖) := by
  set r := Real.exp (-π * z.im)
  have h0 : 0 ≤ r := (Real.exp_pos _).le
  have h1 := r_lt z hz
  have hs : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * r ^ m) := by
    have a := summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
    have b := summable_geometric_of_lt_one h0 h1
    have := (a.mul_left 2).add b
    refine this.congr (fun m => ?_); simp; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
  rw [tJ, norm_mul, norm_e, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have e : ‖(2 * (m : ℂ) + 1)‖ = 2 * (m : ℝ) + 1 := by
    have : (2 * (m : ℂ) + 1) = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_sq_le r h0 h1.le m) (by positivity)

/-- **f32 is the Gaussian theta double sum**, given Jacobi (J) and Gauss (G). -/
theorem f32_eq_theta
    (hJ : ∀ w : ℂ, 0 < w.im → η w ^ 3 =
      ∑' m : ℕ, ((-1 : ℂ) ^ m * (2 * m + 1)) * cexp (2 * π * I * w * (((2 * m + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (hG : ∀ w : ℂ, 0 < w.im → η (2 * w) ^ 2 / η w =
      ∑' k : ℕ, cexp (2 * π * I * w * (((2 * k + 1 : ℕ) : ℂ) ^ 2 / 8)))
    (z : ℂ) (hz : 0 < z.im) :
    f32 z = ∑' p : ℕ × ℕ, tJ z p.1 * tG z p.2 := by
  have h4 : 0 < (4 * z).im := by simp; linarith
  have hne : η (4 * z) ≠ 0 := eta_ne_zero h4
  have hJ4 := hJ (4 * z) h4
  have hG4 := hG (4 * z) h4
  have e8 : (2 * (4 * z)) = 8 * z := by ring
  rw [e8] at hG4
  have hJ' : η (4 * z) ^ 3 = ∑' m, tJ z m := by
    rw [hJ4]; congr 1; funext m; unfold tJ; congr 2; ring
  have hG' : η (8 * z) ^ 2 / η (4 * z) = ∑' k, tG z k := by
    rw [hG4]; congr 1; funext k; unfold tG; congr 1; ring
  have hsplit : f32 z = η (4 * z) ^ 3 * (η (8 * z) ^ 2 / η (4 * z)) := by
    unfold f32; field_simp
  rw [hsplit, hJ', hG', tsum_mul_tsum_of_summable_norm (summable_tJ z hz) (summable_tG z hz)]

end ThetaEta

#print axioms ThetaEta.summable_tJ
#print axioms ThetaEta.f32_eq_theta
