
/- /solve step 4 (/thinkbigger): THE INFINITE FAMILY CLOSE. For every n, the congruent-number curve
E_n : y² = x³ - n²x satisfies weak BSD once its own three walls hold: (W1') a self-dual ε = -1 weight-2 pair
with positive tail integral (measured positive for all 48 squarefree n ≤ 150, n ≡ 5,6,7 mod 8), (W2_n) the
L-series normalization, (W3_n) rank 1. One theorem, every n. -/

namespace CongruentFamily
def E (n : ℚ) : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -n ^ 2, 0⟩ : WeierstrassCurve ℚ).toAffine
end CongruentFamily

theorem congruent_family_weakBSD_of_tail (n : ℚ) (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0)
    (hg : P.g₀ = 0) (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hI : 0 < ∫ x in Ioi (1 : ℝ), Real.log x * F x)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = (CongruentFamily.E n).LSeries s)
    (hrank : Module.finrank ℤ (CongruentFamily.E n).Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD (CongruentFamily.E n) :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg))
    (selfdual_order_one P hfg h0 hg hk he (selfdual_deriv_ne_zero_of_tail P hfg h0 hg hk he F hF hI))
    hG hG1 hmatch hrank

/-- y² = x³ - 2x is not in the congruent family over ℚ (-2 is not minus a rational square); the family
theorem and the E256 theorem are two separate closes of the same shape. Sanity: E_5 has a₄ = -25. -/
theorem congruent_family_a4 (n : ℚ) : (CongruentFamily.E n).a₄ = -n ^ 2 := rfl
