import Mathlib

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

#print axioms GapP.symbol_eq_boundary
#print axioms GapP.lambda_one_zero_of_boundary
