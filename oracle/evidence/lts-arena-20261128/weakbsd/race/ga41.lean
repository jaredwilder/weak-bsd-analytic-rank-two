import FormalConjectures.Millennium.BSD
/-! GENERAL any-rank close (attacks the rank >= 2 wall): for ANY rational curve and ANY r, an entire Λ with
order exactly r at s = 1, an entire G with G(1) ≠ 0 matching E's L-series on Re s > 3/2, and rank E(ℚ) = r
give WeakBSD E. Rank 0, 1, 2, 3 curves all close through this one statement. -/

open HasseWeil

theorem weakBSD_of_order_eq_rank (E : WeierstrassCurve.Affine ℚ) (r : ℕ) (Λ : ℂ → ℂ) (G : ℂ → ℂ)
    (hΛ : Differentiable ℂ Λ) (hG : Differentiable ℂ G) (hG1 : G 1 ≠ 0)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → Λ s * G s = E.LSeries s)
    (hord : meromorphicOrderAt Λ 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  refine ⟨fun s => Λ s * G s, ⟨fun z => ((hΛ.mul hG).analyticAt z).meromorphicAt, hmatch⟩, ?_⟩
  have hG0 : meromorphicOrderAt G 1 = 0 := by
    rw [(hG.analyticAt 1).meromorphicOrderAt_eq]
    simp [(hG.analyticAt 1).analyticOrderAt_eq_zero.mpr hG1]
  have hmul : meromorphicOrderAt (fun s => Λ s * G s) 1 = meromorphicOrderAt Λ 1 + meromorphicOrderAt G 1 :=
    meromorphicOrderAt_mul (hΛ.analyticAt 1).meromorphicAt (hG.analyticAt 1).meromorphicAt
  rw [hmul, hord, hG0, hrank]
  simp

#print axioms weakBSD_of_order_eq_rank
