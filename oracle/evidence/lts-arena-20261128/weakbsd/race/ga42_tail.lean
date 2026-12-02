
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

#print axioms weakBSD_of_cuspForm
