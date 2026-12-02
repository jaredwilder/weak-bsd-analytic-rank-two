import Mathlib

/-!
# (Z) Manin-Drinfeld link 2c: the integrated Hecke relation on vertical rays (/solve step 15, Claude Opus 5.5)

φ(r) := ∫_{t>0} f(r + i t) dt (the modular symbol {r, ∞} up to a factor i). If T_p f = a_p f on the
imaginary axis (TpFun.tp_fun, CLEAN) and the rays are integrable (what Γ0(32)-modularity of f32 supplies at
the cusps 0 and k/p), then   φ(0) + Σ_{k<p} φ(k/p) = a_p · φ(0).
With φ(k/p) - φ(0) ∈ periods (link 3) this is Manin-Drinfeld: (p + 1 - a_p) φ(0) ∈ periods.
-/

open Complex Real MeasureTheory

namespace Link2c

noncomputable def φ (f : ℂ → ℂ) (r : ℝ) : ℂ := ∫ t : ℝ in Set.Ioi 0, f (r + I * t)

/-- **Integrated Hecke relation.** -/
theorem hecke_rays (f : ℂ → ℂ) (p : ℕ) (hp : 0 < p) (ap : ℂ)
    (hT : ∀ t : ℝ, 0 < t → (p : ℂ) * f (p * (I * t)) +
        (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, f ((I * t + k) / p) = ap * f (I * t))
    (hI0 : IntegrableOn (fun t : ℝ => f (I * t)) (Set.Ioi 0))
    (hIp : IntegrableOn (fun t : ℝ => f (p * (I * t))) (Set.Ioi 0))
    (hIk : ∀ k ∈ Finset.range p, IntegrableOn (fun t : ℝ => f ((I * t + k) / p)) (Set.Ioi 0)) :
    φ f 0 + ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p) = ap * φ f 0 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  -- substitution 1: ∫ f(p·it) dt = (1/p) φ(0)
  have hsub0 : ∫ t : ℝ in Set.Ioi 0, f (p * (I * t)) = (1 / (p : ℂ)) * φ f 0 := by
    have := integral_comp_mul_left_Ioi (fun u : ℝ => f (I * u)) (0 : ℝ) hp'
    simp only [mul_zero] at this
    have e : ∀ t : ℝ, f (p * (I * t)) = (fun u : ℝ => f (I * u)) (p * t) := by
      intro t; simp only; congr 1; push_cast; ring
    simp_rw [e]
    rw [this, φ]
    simp only [Complex.ofReal_zero, zero_add, real_smul]
    push_cast; field_simp
  -- substitution 2: ∫ f((it + k)/p) dt = p φ(k/p)
  have hsubk : ∀ k : ℕ, ∫ t : ℝ in Set.Ioi 0, f ((I * t + k) / p) = (p : ℂ) * φ f ((k : ℝ) / p) := by
    intro k
    have hq : (0 : ℝ) < 1 / p := by positivity
    have := integral_comp_mul_left_Ioi (fun u : ℝ => f (((k : ℝ) / p : ℝ) + I * u)) (0 : ℝ) hq
    simp only [mul_zero] at this
    have e : ∀ t : ℝ, f ((I * t + k) / p) = (fun u : ℝ => f (((k : ℝ) / p : ℝ) + I * u)) (1 / p * t) := by
      intro t; simp only; congr 1; push_cast; field_simp; ring
    simp_rw [e]
    rw [this, φ]
    simp only [real_smul]
    push_cast; field_simp
  -- integrate the Hecke identity along the imaginary axis
  have hint : ∫ t : ℝ in Set.Ioi 0, ((p : ℂ) * f (p * (I * t)) +
      (1 / (p : ℂ)) * ∑ k ∈ Finset.range p, f ((I * t + k) / p)) =
      ∫ t : ℝ in Set.Ioi 0, ap * f (I * t) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => hT t ht
  rw [integral_add (hIp.const_mul _) ((integrable_finset_sum _ hIk).const_mul _),
    integral_const_mul, integral_const_mul, integral_finset_sum _ hIk, integral_const_mul] at hint
  rw [hsub0] at hint
  simp_rw [hsubk] at hint
  rw [← Finset.mul_sum] at hint
  have h0 : φ f 0 = ∫ t : ℝ in Set.Ioi 0, f (I * t) := by
    simp [φ]
  rw [← h0] at hint
  calc φ f 0 + ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p)
      = (p : ℂ) * (1 / (p : ℂ) * φ f 0) + 1 / (p : ℂ) * ((p : ℂ) * ∑ k ∈ Finset.range p, φ f ((k : ℝ) / p)) := by
        field_simp
    _ = ap * φ f 0 := hint

end Link2c

#print axioms Link2c.hecke_rays
