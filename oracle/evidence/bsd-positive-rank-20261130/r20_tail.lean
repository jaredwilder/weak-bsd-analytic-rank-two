
/-- /solve step 15 (/jspace): THE CERTIFICATE CLOSE. A self-dual ε = -1 weight-2 pair whose kernel is a
q-series Σ a_k e^{-ckx} with |a_k| ≤ k has analytic order exactly 1 at s = 1 as soon as finitely many
per-term lower bounds beat the explicit geometric tail. The analytic wall of a rank-one weak BSD close is
now a finite list of inequalities. -/
theorem selfdual_order_one_of_certificate (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ k, |a k| ≤ k)
    (hF : ∀ x, P.f x = ((∑' k : ℕ, a k * Real.exp (-(c * k * x)) : ℝ) : ℂ)) (K : ℕ) (lo : ℕ → ℝ)
    (hlo : ∀ k ∈ Finset.range K, lo k ≤ a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x)
    (hcert : ∑' k : ℕ, Real.exp (-c * (k + K : ℕ)) / c ^ 2 < ∑ k ∈ Finset.range K, lo k) :
    meromorphicOrderAt P.Λ 1 = 1 := by
  refine selfdual_order_one_of_tail_ne P hfg h0 hg hk he
    (fun x => ∑' k : ℕ, a k * Real.exp (-(c * k * x))) hF ?_
  have hb := tail_integral_head_bound hc ha K
  have hS : ∑ k ∈ Finset.range K, lo k ≤
      ∑ k ∈ Finset.range K, a k * ∫ x in Ioi (1 : ℝ), Real.exp (-((c * k) * x)) * Real.log x :=
    Finset.sum_le_sum hlo
  have hpos : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * ∑' k : ℕ, a k * Real.exp (-(c * k * x)) := by
    have := (abs_le.mp hb).1
    linarith
  exact hpos.ne'
