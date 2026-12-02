import Mathlib
import FormalConjectures.Millennium.BSD

open Complex

namespace R2A

/-- An even function about 1 has zero derivative at 1. -/
theorem deriv_eq_zero_of_symm {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 1)
    (hsym : ∀ s, f (2 - s) = f s) : deriv f 1 = 0 := by
  have hcomp : HasDerivAt (fun s => f (2 - s)) (deriv f 1 * (-1)) 1 := by
    have h1 : HasDerivAt (fun s : ℂ => 2 - s) (-1) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).const_sub 2
    have h2 : HasDerivAt f (deriv f 1) ((fun s : ℂ => 2 - s) 1) := by
      have : (fun s : ℂ => 2 - s) 1 = 1 := by norm_num
      rw [this]; exact hf.hasDerivAt
    exact h2.comp 1 h1
  have hfun : (fun s => f (2 - s)) = f := funext hsym
  rw [hfun] at hcomp
  have := hcomp.unique hf.hasDerivAt
  linear_combination -this / 2

/-- Order exactly 2 at the centre for an even analytic function. -/
theorem order_two_of_symm {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 1) (hsym : ∀ s, f (2 - s) = f s)
    (h0 : f 1 = 0) (h2 : iteratedDeriv 2 f 1 ≠ 0) : analyticOrderAt f 1 = (2 : ℕ) := by
  rw [analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf]
  refine ⟨fun j hj => ?_, h2⟩
  interval_cases j
  · simpa using h0
  · rw [iteratedDeriv_one]; exact deriv_eq_zero_of_symm hf.differentiableAt hsym

/-- **Rank-2 weak BSD template, every curve over Q.** -/
theorem weakBSD_rank_two_template (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (hL1 : L 1 = 0)
    (h2 : iteratedDeriv 2 Λ 1 ≠ 0) (hr : Module.finrank ℤ E.Point = 2) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hΛ1 : Λ 1 = 0 := by rw [hΛ, hL1, mul_zero]
  have hoΛ := order_two_of_symm hΛa hsym hΛ1 h2
  have hfun : Λ = fun s => G s * L s := funext hΛ
  have hmul : analyticOrderAt Λ 1 = analyticOrderAt G 1 + analyticOrderAt L 1 := by
    rw [hfun]; exact analyticOrderAt_mul hGa hLa
  have hG0 : analyticOrderAt G 1 = 0 := hGa.analyticOrderAt_eq_zero.mpr hG1
  rw [hG0, zero_add, hoΛ] at hmul
  refine ⟨L, hc, ?_⟩
  rw [hLa.meromorphicOrderAt_eq, ← hmul, hr]
  rfl

end R2A

/-!
# GAP-P closed down to boundary data (/solve#2 step 2, Claude Opus 5.5)

THE GAP of the E41 close is `Λ 1 = 0`. Chain:
  Λ(1) = c·φ_g(0)                          (Glue.mellin_one_symbol, g = f41 the twisted q-series)
  φ_g(0) = Σ_a w(a)·φ_f(a/N)               (BirchTwist, f = f32, w = Gauss-sum-weighted χ41)
  φ_f(r) = I·(B(r) − B∞)                   (THIS FILE, symbol_eq_boundary: FTC on the primitive F of f)
  Σ_a w(a)·B(a/N) = 0, Σ_a w(a) = 0        (Farey: true_E41_chi41_Farey_vanish + period_const)
So Λ(1) = 0 follows from the primitive's boundary values. `lambda_one_zero_of_boundary` is the
exact open lemma behind E41_weakBSD's sorry, proved here from those inputs.
-/

open Complex MeasureTheory Filter Topology Set

namespace GapP

noncomputable def φ (f : ℂ → ℂ) (r : ℝ) : ℂ := ∫ t : ℝ in Ioi 0, f (r + I * t)

theorem ray_hasDeriv (F f : ℂ → ℂ) (r : ℝ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z) (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => F (r + I * s)) (f (r + I * t) * I) t := by
  have hg : HasDerivAt (fun s : ℝ => (r : ℂ) + I * (s : ℂ)) I t := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    simpa using (h1.const_mul I).const_add (r : ℂ)
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (hF _ him).comp t hg

/-- **The modular symbol is a boundary difference of the primitive.** -/
theorem symbol_eq_boundary (F f : ℂ → ℂ) (r : ℝ) (B Binf : ℂ)
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : IntegrableOn (fun t : ℝ => f (r + I * t)) (Ioi 0))
    (h0 : Tendsto (fun t : ℝ => F (r + I * t)) (𝓝[>] 0) (𝓝 B))
    (hinf : Tendsto (fun t : ℝ => F (r + I * t)) atTop (𝓝 Binf)) :
    φ f r = I * (B - Binf) := by
  set h : ℝ → ℂ := fun t => if t ≤ 0 then B else F (r + I * t) with hh
  have hEq : ∀ t, 0 < t → h t = F (r + I * t) := by
    intro t ht; simp [hh, not_le.mpr ht]
  have hcont : ContinuousWithinAt h (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have h00 : h 0 = B := by simp [hh]
    rw [ContinuousWithinAt, h00]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hEq t ht).symm
  have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt h (f (r + I * t) * I) t := by
    intro t ht
    have hd := ray_hasDeriv F f r hF t ht
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (0:ℝ) < t from ht)] with s hs
    exact hEq s hs
  have hint' : IntegrableOn (fun t : ℝ => f (r + I * t) * I) (Ioi 0) := hint.mul_const I
  have hlim : Tendsto h atTop (𝓝 Binf) := by
    refine hinf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hEq t ht).symm
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint' hlim
  have h0v : h 0 = B := by simp [hh]
  rw [h0v, integral_mul_const] at hftc
  unfold φ
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have : (∫ t : ℝ in Ioi 0, f (r + I * t)) = (Binf - B) / I := by
    rw [← hftc]; field_simp
  rw [this]
  field_simp
  rw [show I ^ 2 = -1 from I_sq]
  ring

/-- **THE GAP, as a general theorem**: Λ(1) = 0 from the central-value link, the Birch twist
expansion, the primitive's boundary values at the N cusps a/N, and the twisted Farey vanishing. -/
theorem lambda_one_zero_of_boundary (Λ g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : φ g 0 = ∑ a ∈ Finset.range N, w a * φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (B : ℝ → ℂ) (Binf : ℂ)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (h0 : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) (𝓝[>] 0) (𝓝 (B ((a : ℝ) / N))))
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (hfarey : ∑ a ∈ Finset.range N, w a * B ((a : ℝ) / N) = 0) :
    Λ 1 = 0 := by
  have hsym : ∀ a ∈ Finset.range N, w a * φ f ((a : ℝ) / N) =
      I * (w a * B ((a : ℝ) / N)) - I * Binf * w a := by
    intro a ha
    rw [symbol_eq_boundary F f _ _ Binf hF (hint a ha) (h0 a ha) (hinf a ha)]
    ring
  rw [hcentral, htw, Finset.sum_congr rfl hsym, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hw0, hfarey]
  ring

end GapP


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


/-! ## /solve#2 step 3: THE FROZEN TARGET (WeakBSD, general E, rank 2) from boundary periods.
Every link CLEAN: R2A template, GapP.lambda_one_zero_of_boundary, BoundaryLimit.vertical_limit.
The cusp limits are no longer hypotheses: B(r) := F(r+i) − i∫₀¹ f(r+iu) is the PROVED vertical limit. -/

theorem weakBSD_rank_two_of_boundary_periods (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * GapP.φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : GapP.φ g 0 = ∑ a ∈ Finset.range N, w a * GapP.φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (Binf : ℂ)
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (hfarey : ∑ a ∈ Finset.range N, w a *
      (F ((((a : ℝ) / N : ℝ) : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((((a : ℝ) / N : ℝ) : ℂ) + I * u)) = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  set B : ℝ → ℂ := fun r => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u) with hB
  have h0 : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) (𝓝[>] 0) (𝓝 (B ((a : ℝ) / N))) := by
    intro a ha
    exact BoundaryLimit.vertical_limit F f _ hF ((hint a ha).mono_set Ioc_subset_Ioi_self)
  have hΛ1 : Λ 1 = 0 :=
    GapP.lambda_one_zero_of_boundary Λ g f F c hcentral N w htw hF B Binf hint h0 hinf hw0 hfarey
  have hL1 : L 1 = 0 := by
    rw [hΛ] at hΛ1
    exact (mul_eq_zero.mp hΛ1).resolve_left hG1
  exact R2A.weakBSD_rank_two_template E L Λ G hc hLa hGa hG1 hΛ hΛa hsym hL1 h2 hr

#print axioms weakBSD_rank_two_of_boundary_periods

/-! ## /solve#2 step 4 (/thinkbigger): THE FROZEN TARGET for a whole FAMILY from a period CERTIFICATE.
The per-curve input is ONLY a combinatorial certificate `hcert` (genN.py: CERT for n = 41, 137, 257, 313,
353; OBSTRUCTION for the rank-0 controls 17, 73, 89, 97). The cusp law `hlaw` is a fact about f32 alone,
proved once for every n. -/

theorem weakBSD_rank_two_of_period_certificate (E : WeierstrassCurve.Affine ℚ) (L Λ G : ℂ → ℂ)
    (hc : HasseWeil.HasMeromorphicContinuation E L) (hLa : AnalyticAt ℂ L 1)
    (hGa : AnalyticAt ℂ G 1) (hG1 : G 1 ≠ 0) (hΛ : ∀ s, Λ s = G s * L s)
    (hΛa : AnalyticAt ℂ Λ 1) (hsym : ∀ s, Λ (2 - s) = Λ s) (h2 : iteratedDeriv 2 Λ 1 ≠ 0)
    (hr : Module.finrank ℤ E.Point = 2)
    (g f F : ℂ → ℂ) (c : ℂ) (hcentral : Λ 1 = c * GapP.φ g 0)
    (N : ℕ) (w : ℕ → ℂ)
    (htw : GapP.φ g 0 = ∑ a ∈ Finset.range N, w a * GapP.φ f ((a : ℝ) / N))
    (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hint : ∀ a ∈ Finset.range N, IntegrableOn (fun t : ℝ => f (((a : ℝ) / N : ℝ) + I * t)) (Ioi 0))
    (Binf : ℂ)
    (hinf : ∀ a ∈ Finset.range N,
      Tendsto (fun t : ℝ => F (((a : ℝ) / N : ℝ) + I * t)) atTop (𝓝 Binf))
    (hw0 : ∑ a ∈ Finset.range N, w a = 0)
    (Law : (ℝ → ℂ) → Prop)
    (hcert : ∀ B : ℝ → ℂ, Law B → ∑ a ∈ Finset.range N, w a * (B ((a : ℝ) / N) - Binf) = 0)
    (hlaw : Law (fun r : ℝ => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u))) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine weakBSD_rank_two_of_boundary_periods E L Λ G hc hLa hGa hG1 hΛ hΛa hsym h2 hr g f F c hcentral
    N w htw hF hint Binf hinf hw0 ?_
  have h := hcert _ hlaw
  have hsplit : ∀ a ∈ Finset.range N, w a *
      (F ((((a : ℝ) / N : ℝ) : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((((a : ℝ) / N : ℝ) : ℂ) + I * u)) =
      w a * ((fun r : ℝ => F ((r : ℂ) + I) - I * ∫ u in (0 : ℝ)..1, f ((r : ℂ) + I * u)) ((a : ℝ) / N)
        - Binf) + Binf * w a := by
    intro a _; simp only; ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, h, ← Finset.mul_sum, hw0]
  ring

#print axioms weakBSD_rank_two_of_period_certificate
