import Mathlib

/-!
# Cusp boundary values from ray integrability alone (/solve#2 step 3 /jspace, Claude Opus 5.5)

jspace idea (E2 lead #8, re-derived): F(r+it) = F(r+i) − i·∫_t^1 f(r+iu) du by FTC on [t,1], and the
right side has a limit as t → 0+ as soon as u ↦ f(r+iu) is integrable on (0,1]. So the boundary value
B(r) exists with NO modular transformation and NO cusp expansion. With f32_ray_integrable (CLEAN) this
discharges the `h0` input of GapP.lambda_one_zero_of_boundary at every rational cusp.
-/

open Complex MeasureTheory Filter Topology Set intervalIntegral

namespace BoundaryLimit

theorem ray_hasDeriv (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * t) * I) t := by
  have hg : HasDerivAt (fun s : ℝ => (r : ℂ) + I * (s : ℂ)) I t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.const_mul I).const_add (r : ℂ)
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (hF _ him).comp t hg

/-- FTC on the vertical segment [t, 1]. -/
theorem ray_ftc (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun u : ℝ => f (r + I * u)) (Ioc 0 1)) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    F (r + I * t) = F (r + I) - I * ∫ u in t..1, f (r + I * u) := by
  have hderiv : ∀ x ∈ uIcc t 1, HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * x) * I) x := by
    intro x hx
    rw [uIcc_of_le ht1] at hx
    exact ray_hasDeriv F f r hF x (lt_of_lt_of_le ht hx.1)
  have hii : IntervalIntegrable (fun u : ℝ => f (r + I * u) * I) volume t 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht1]
    exact (hint.mono_set (Ioc_subset_Ioc_left ht.le)).mul_const I
  have h := integral_eq_sub_of_hasDerivAt hderiv hii
  rw [intervalIntegral.integral_mul_const] at h
  simp only [Complex.ofReal_one, mul_one] at h
  linear_combination h

/-- **The cusp boundary value exists** (vertical limit), from ray integrability on (0,1]. -/
theorem vertical_limit (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun u : ℝ => f (r + I * u)) (Ioc 0 1)) :
    Tendsto (fun t : ℝ => F (r + I * t)) (𝓝[>] 0)
      (𝓝 (F (r + I) - I * ∫ u in (0 : ℝ)..1, f (r + I * u))) := by
  have hIcc : IntegrableOn (fun u : ℝ => f (r + I * u)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]; exact hint
  have hcont := continuousOn_primitive_interval_left hIcc
  have hc0 : ContinuousWithinAt (fun x : ℝ => ∫ u in x..1, f (r + I * u)) (Icc 0 1) 0 := by
    have := hcont 0 (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)
    rwa [uIcc_of_le zero_le_one] at this
  have hlim : Tendsto (fun x : ℝ => ∫ u in x..1, f (r + I * u)) (𝓝[>] 0)
      (𝓝 (∫ u in (0 : ℝ)..1, f (r + I * u))) := by
    have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := by
      have hmem : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := by
        have : Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT zero_lt_one
        exact mem_of_superset this Ioc_subset_Icc_self
      exact nhdsWithin_le_iff.mpr hmem
    exact hc0.tendsto.mono_left hmono
  have hev : (fun t : ℝ => F (r + I) - I * ∫ u in t..1, f (r + I * u)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => F (r + I * t)) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
    exact (ray_ftc F f r hF hint t ht.1 ht.2).symm
  exact ((tendsto_const_nhds.sub (hlim.const_mul I))).congr' hev

end BoundaryLimit

#print axioms BoundaryLimit.ray_ftc
#print axioms BoundaryLimit.vertical_limit
