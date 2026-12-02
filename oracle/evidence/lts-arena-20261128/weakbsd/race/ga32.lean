import FormalConjectures.Millennium.BSD
/-! GENERAL rank-one close (any rational elliptic curve E): an entire completed L-function Λ of analytic order 1
at s = 1, an entire normalization G with G(1) ≠ 0 matching E's L-series on Re s > 3/2, and rank E(ℚ) = 1
give WeakBSD E. This is the last link E5_weakBSD instantiates. -/

open HasseWeil

theorem weakBSD_of_order_one_rank_one (E : WeierstrassCurve.Affine ℚ) (Λ : ℂ → ℂ) (G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = 1)
    (hrank : Module.finrank ℤ E.Point = 1) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hG0 : meromorphicOrderAt G 1 = 0 := by
    first
    | exact (meromorphicOrderAt_eq_zero_iff (hG.analyticAt 1).meromorphicAt).mpr hG1
    | (rw [(hG.analyticAt 1).meromorphicOrderAt_eq]; simp [(hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1])
  have hmul : meromorphicOrderAt (fun s => Λ s * G s) 1 = meromorphicOrderAt Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hG0, hrank]
  rfl

#print axioms weakBSD_of_order_one_rank_one
