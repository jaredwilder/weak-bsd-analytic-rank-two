import FormalConjectures.Millennium.BSD

/-! /solve run 3 step 1 (/impossible): shot at the close. weakBSD for one curve over ℚ reduces to
three named pieces: a continuation L, order 0 of L at 1, and rank 0. -/

open WeierstrassCurve.Affine HasseWeil

attribute [local instance] EllipticCurveRank.mordell_weil

theorem weakBSD_of_rank_zero (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ)
    (hL : HasMeromorphicContinuation E L) (h1 : meromorphicOrderAt L 1 = 0)
    (hr : Module.finrank ℤ E.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E :=
  ⟨L, hL, by rw [h1, hr]; rfl⟩
