
/-- /solve step 17 (/jspace): THE FAMILY CLOSE FROM A FINITE CERTIFICATE. For every n, E_n : y² = x³ - n²x
satisfies weak BSD once (W1-cert) its self-dual ε = -1 q-series pair passes a finite per-term certificate,
(W2) the L-series normalization holds, (W3) its rank is 1. No analytic hypothesis left. -/
theorem congruent_family_weakBSD_of_certificate (n : ℚ) (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k)
    (hF : ∀ x, P.f x = ((∑' k : ℕ, a k * Real.exp (-(c * k * x)) : ℝ) : ℂ)) (K : ℕ) (lo : ℕ → ℝ)
    (hlo : ∀ k ∈ Finset.range K, lo k ≤ a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x)
    (hcert : ∑' k : ℕ, Real.exp (-c * (k + K : ℕ)) / c ^ 2 < ∑ k ∈ Finset.range K, lo k)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s)
    (hrank : Module.finrank ℤ (CongruentFamily.E n).Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n) :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one_of_certificate P hfg h0 hg hk he hc ha hF K lo hlo hcert) hG hG1 hmatch hrank
