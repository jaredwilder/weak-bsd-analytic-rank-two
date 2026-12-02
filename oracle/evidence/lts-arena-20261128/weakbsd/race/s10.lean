import FormalConjectures.Millennium.BSD
/-! /solve step 7 (/jspace): Mellin of the CM kernel = π^{-s} Γ(s) × lattice Dirichlet series (given absolute
convergence of the coefficient series). -/
open HurwitzZeta

theorem cmKernel_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun nm : ℤ × ℤ =>
      ‖((nm.2 + b : ℝ) : ℂ)‖ / ((nm.1 + a) ^ 2 + (nm.2 + b) ^ 2 : ℝ) ^ s.re) :
    HasSum (fun nm : ℤ × ℤ => (Real.pi : ℂ) ^ (-s) * Complex.Gamma s * ((nm.2 + b : ℝ) : ℂ) /
        (((nm.1 + a) ^ 2 + (nm.2 + b) ^ 2 : ℝ) : ℂ) ^ s)
      (mellin (fun t : ℝ => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin_pi_mul₀ (fun _ => by positivity) hs (fun t ht => ?_) hsum
  have h := (cmKernel_hasSum_lattice' a b ht)
  convert h using 1
  funext nm
  split_ifs with h0
  · have hb : (nm.2 : ℝ) + b = 0 := by nlinarith [sq_nonneg ((nm.1 : ℝ) + a), sq_nonneg ((nm.2 : ℝ) + b)]
    simp [hb]
  · push_cast; simp only [mul_add, add_mul, Complex.exp_add]; ring
where
  cmKernel_hasSum_lattice' (a b : ℝ) {t : ℝ} (ht : 0 < t) :
      HasSum (fun nm : ℤ × ℤ => (((Real.exp (-Real.pi * (nm.1 + a) ^ 2 * t) *
          ((nm.2 + b) * Real.exp (-Real.pi * (nm.2 + b) ^ 2 * t))) : ℝ) : ℂ))
        ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ) := by
    have hE := hasSum_int_evenKernel a ht
    have hO := hasSum_int_oddKernel b ht
    have sE := summable_abs_iff.mpr hE.summable
    have sO := summable_abs_iff.mpr hO.summable
    exact Complex.hasSum_ofReal.mpr (hE.mul hO (summable_mul_of_summable_norm (f := fun n : ℤ => Real.exp (-Real.pi * (n + a) ^ 2 * t))
      (g := fun m : ℤ => (m + b) * Real.exp (-Real.pi * (m + b) ^ 2 * t)) sE sO))
