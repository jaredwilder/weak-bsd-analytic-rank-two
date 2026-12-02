
/-- OPEN: the modular route to WeakBSD for ANY curve, reduced in the kernel to ONE named gap: a width-1 weight-2
cusp form whose q-coefficients are E's Dirichlet coefficients and whose L has order rank E(ℚ) at 1. For the
eta-quotient curves the transformation laws of that form are CLEAN (js15, tb16, js17d, tb18, k19r1b). -/
theorem weakBSD_modular_route (E : WeierstrassCurve.Affine ℚ) (a : ℕ → ℂ)
    (hE : ∀ s : ℂ, ((2 : ℤ) : ℝ) + 1 < s.re → HasSum (fun n : ℕ => a n / (n : ℂ) ^ s) (E.LSeries s))
    (hEd : DifferentiableOn ℂ E.LSeries {s : ℂ | 3 / 2 < s.re}) :
    WeierstrassCurve.Affine.NumberField.WeakBSD E := by
  obtain ⟨Γ, h, f, hw, hcoeff, hord⟩ : ∃ (Γ : Subgroup (GL (Fin 2) ℝ)) (h : Γ.IsArithmetic) (f : CuspForm Γ 2),
      Γ.strictWidthInfty = 1 ∧ (∀ n : ℕ, (qExpansion Γ.strictWidthInfty f).coeff n = a n) ∧
      (letI := h
       meromorphicOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = Module.finrank ℤ E.Point) := by
    sorry -- GAP: the eta-quotient (or theta) cusp form with E's coefficients, and analytic order = rank
  letI := h
  exact weakBSD_of_cusp_coeff hw (two_pos : (0 : ℤ) < 2) f E a hcoeff hE hEd _ hord rfl

#print axioms weakBSD_modular_route
