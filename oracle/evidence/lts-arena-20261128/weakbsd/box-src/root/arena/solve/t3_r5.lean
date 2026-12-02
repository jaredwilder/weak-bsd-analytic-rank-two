import FormalConjectures.Millennium.BSD
open Complex

/-! /solve (third BSD session) step 2 (/thinkbigger): THE FROZEN TARGET, positive rank. Weak BSD for
E : y² = x³ - 2x (rank 1) from exactly three named walls: (W1) a self-dual ε = -1 weight-2 pair P whose
real kernel is positive on (1,∞); (W2) the normalization Λ·G = E.LSeries on Re s > 3/2, G entire, G 1 ≠ 0;
(W3) rank E(ℚ) = 1. The analytic order is 1 by t3_r4 (kernel-CLEAN). -/

namespace E256
def E : WeierstrassCurve.Affine ℚ := (⟨0, 0, 0, -2, 0⟩ : WeierstrassCurve ℚ).toAffine
end E256

theorem weakBSD_of_order_one {E : WeierstrassCurve.Affine ℚ} {Λ G : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) (hord : meromorphicOrderAt Λ 1 = 1)
    (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hrank : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.analyticAt z).mul (hG.analyticAt z)).meromorphicAt,
    fun s hs => hmatch s hs⟩, ?_⟩
  have hGo : meromorphicOrderAt G 1 = 0 := by
    have ha := hG.analyticAt 1
    rw [ha.meromorphicOrderAt_eq]
    simp [ha.analyticOrderAt_eq_zero.mpr hG1]
  show meromorphicOrderAt (Λ * G) 1 = _
  rw [meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt, hord, hGo,
    hrank]
  rfl

/-- THE CLOSE for y² = x³ - 2x, reduced to the three walls; W2 and W3 are the open gaps (W3 is the RACE
agent's rank half, W1's pair + W2 are this session's L-side). -/
theorem E256_weakBSD (P : WeakFEPair ℂ) (hfg : P.g = P.f) (h0 : P.f₀ = 0) (hg : P.g₀ = 0)
    (hk : P.k = 2) (he : P.ε = -1) (F : ℝ → ℝ) (hF : ∀ x, P.f x = (F x : ℂ))
    (hpos : ∀ x, 1 < x → 0 < F x) (hord : meromorphicOrderAt P.Λ 1 = 1)
    {G : ℂ → ℂ} (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → P.Λ s * G s = E256.E.LSeries s)
    (hrank : Module.finrank ℤ E256.E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E256.E :=
  weakBSD_of_order_one (fun s => P.differentiableAt_Λ (Or.inr h0) (Or.inr hg)) hord hG hG1 hmatch hrank
