import FormalConjectures.Millennium.BSD
/-! /solve step 6 (/thinkbigger) shot 2: the CM kernel IS a double lattice sum over ℤ × ℤ - the input that
`hasSum_mellin_pi_mul₀` turns into Γ-factor × Dirichlet series with p(n,m) = (n+a)² + (m+b)². -/
open HurwitzZeta

theorem cmKernel_hasSum_lattice (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun nm : ℤ × ℤ => Real.exp (-Real.pi * (nm.1 + a) ^ 2 * t) *
        ((nm.2 + b) * Real.exp (-Real.pi * (nm.2 + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have hE := hasSum_int_evenKernel a ht
  have hO := hasSum_int_oddKernel b ht
  have sE : Summable fun n : ℤ => ‖Real.exp (-Real.pi * (n + a) ^ 2 * t)‖ :=
    (summable_abs_iff.mpr hE.summable)
  have sO : Summable fun m : ℤ => ‖(m + b) * Real.exp (-Real.pi * (m + b) ^ 2 * t)‖ :=
    (summable_abs_iff.mpr hO.summable)
  exact hE.mul hO (summable_mul_of_summable_norm sE sO)
