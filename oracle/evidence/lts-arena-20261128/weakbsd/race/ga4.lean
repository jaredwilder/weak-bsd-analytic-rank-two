import FormalConjectures.WeakBSDPriv.E32Close
/-! GAP A piece 4: the Mellin identity for EVERY mod-20 shifted coset of the Gaussian lattice
(x, y) = (20n + q, 20m + p): Mellin(evenKernel(p/20)·oddKernel(q/20)) = Γ(s)(1/20)(π/400)^{-s} Σ x/(x²+y²)^s.
These are E5's 50 twisted cosets (q odd, so x ≠ 0). -/

open HurwitzZeta

theorem lattice20_summable {σ : ℝ} (hσ : 3 / 2 < σ) (q p : ℤ) :
    Summable fun mn : ℤ × ℤ => |((20 * mn.2 + q : ℤ) : ℝ)| /
      ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![20 * mn.2 + q, 20 * mn.1 + p]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

theorem term_scale20 (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 20 : ℝ) : ℂ) / ((Real.pi * ((y / 20) ^ 2 + (x / 20) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 400 := by positivity
  have hrw : Real.pi * ((y / 20) ^ 2 + (x / 20) ^ 2) = (Real.pi / 400) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 400 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

theorem lat20_mellin (q p : ℤ) (hq : q % 2 = 1) {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 20 : ℂ) * ((Real.pi / 400 : ℝ) : ℂ) ^ (-s) *
        ((((20 * mn.2 + q : ℤ) : ℝ) : ℂ) /
          (((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((evenKernel (((p : ℝ) / 20 : ℝ) : UnitAddCircle) t *
        oddKernel (((q : ℝ) / 20 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hpi : 0 < Real.pi / 400 := by positivity
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + (q : ℝ) / 20 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + ((mn.2 : ℝ) + (q : ℝ) / 20) ^ 2)) ^ s.re := by
    have := ((lattice20_summable hs q p).mul_left ((Real.pi / 400) ^ (-s.re) / 20))
    refine this.congr fun mn => ?_
    have hrw : Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + ((mn.2 : ℝ) + (q : ℝ) / 20) ^ 2) =
        (Real.pi / 400) * ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) := by
      push_cast; ring
    have habs : ‖(((mn.2 : ℝ) + (q : ℝ) / 20 : ℝ) : ℂ)‖ = |((20 * mn.2 + q : ℤ) : ℝ)| / 20 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; push_cast
      rw [show (mn.2 : ℝ) + (q : ℝ) / 20 = (20 * mn.2 + q) / 20 by ring, abs_div]; norm_num
    have hq0 : 0 < (((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 := by
      have : ((20 * mn.2 + q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * mn.2 + q : ℤ) ≠ 0 by omega)
      positivity
    rw [hrw, habs, Real.mul_rpow hpi.le hq0.le, Real.rpow_neg hpi.le]
    have h1 : (Real.pi / 400) ^ s.re ≠ 0 := (Real.rpow_pos_of_pos hpi _).ne'
    have h2 : ((((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2) ^ s.re ≠ 0 :=
      (Real.rpow_pos_of_pos hq0 _).ne'
    field_simp
  have h := theta_product_mellin ((p : ℝ) / 20) ((q : ℝ) / 20) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((20 * mn.2 + q : ℤ) : ℝ)) ^ 2 + (((20 * mn.1 + p : ℤ) : ℝ)) ^ 2 := by
    have : ((20 * mn.2 + q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (20 * mn.2 + q : ℤ) ≠ 0 by omega)
    positivity
  have key := term_scale20 (((20 * mn.2 + q : ℤ) : ℝ)) (((20 * mn.1 + p : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + (q : ℝ) / 20) = ((20 * mn.2 + q : ℤ) : ℝ) / 20 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + (p : ℝ) / 20) ^ 2 + (((20 * mn.2 + q : ℤ) : ℝ) / 20) ^ 2) =
      Real.pi * ((((20 * mn.1 + p : ℤ) : ℝ) / 20) ^ 2 + (((20 * mn.2 + q : ℤ) : ℝ) / 20) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

#print axioms lat20_mellin
