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


open UpperHalfPlane hiding I

/-- THE MODULAR BRIDGE (any rational curve, any rank): if E's L-series agrees on Re s > 3/2 with the L-function
of ANY cusp form f (any arithmetic Γ, any weight k > 0), the analytic continuation is FREE from Mathlib's
`CuspForm.differentiable_L`; analytic order = rank then gives WeakBSD E. This replaces every hand-built kernel FE
with one coefficient match. -/
theorem weakBSD_of_cuspForm {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ} (hk : 0 < k)
    {F : Type*} [FunLike F ℍ ℂ] [CuspFormClass F Γ k] (f : F)
    (E : WeierstrassCurve.Affine ℚ) (r : ℕ)
    (hmatch : ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L hk f s = E.LSeries s)
    (hord : meromorphicOrderAt (ModularForm.L hk f) 1 = r)
    (hrank : Module.finrank ℤ E.Point = r) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  have hL : Differentiable ℂ (ModularForm.L hk f) := CuspForm.differentiable_L hk f
  refine weakBSD_of_order_eq_rank E r (ModularForm.L hk f) (fun _ => 1) hL (differentiable_const 1)
    one_ne_zero ?_ hord hrank
  intro s hs
  simpa using hmatch s hs


/-- GENERAL modular close (any curve): ONE cusp form of weight 2 on ANY arithmetic Γ whose L-function equals
E's L-series and vanishes at s = 1 to order rank E(ℚ) gives WeakBSD E. -/
theorem weakBSD_of_modular_order (E : WeierstrassCurve.Affine ℚ)
    (hmod : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      letI := h
      (∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s) ∧
      meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = Module.finrank ℤ E.Point) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hmatch, hord⟩ := hmod
  letI := h
  exact weakBSD_of_cuspForm (two_pos : (0 : ℤ) < 2) f E _ hmatch hord rfl

#print axioms weakBSD_of_modular_order

/-- THE UNIVERSAL STATEMENT, reduced in the kernel to exactly TWO named walls (OPEN). -/
theorem weakBSD_universal_two_walls (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hmatch⟩ : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      letI := h
      ∀ s : ℂ, 3 / 2 < s.re → ModularForm.L (two_pos : (0 : ℤ) < 2) f s = E.LSeries s := by
    sorry -- WALL 1: MODULARITY (Wiles 1995, Breuil–Conrad–Diamond–Taylor 2001); not in Mathlib
  letI := h
  have hord : meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 =
      Module.finrank ℤ E.Point := by
    sorry -- WALL 2: ORDER = RANK (Gross–Zagier + Kolyvagin for analytic rank ≤ 1; open beyond)
  exact weakBSD_of_cuspForm (two_pos : (0 : ℤ) < 2) f E _ hmatch hord rfl

#print axioms weakBSD_universal_two_walls
