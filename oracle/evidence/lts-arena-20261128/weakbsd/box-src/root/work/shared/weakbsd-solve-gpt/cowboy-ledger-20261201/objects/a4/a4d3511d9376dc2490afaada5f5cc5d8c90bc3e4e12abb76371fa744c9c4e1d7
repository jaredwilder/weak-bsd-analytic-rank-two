import FormalConjectures.WeakBSDPriv.E32Close
/- 36a1 normalization engine: the SCALED theta-product Mellin identity (E32 had alpha = beta = 1). -/
open HurwitzZeta
set_option maxHeartbeats 1000000

theorem theta_product_hasSumS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * (α * t)) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * (β * t))))
      (evenKernel (a : UnitAddCircle) (α * t) * oddKernel (b : UnitAddCircle) (β * t)) := by
  have h1 := hasSum_int_evenKernel a (mul_pos hα ht)
  have h2 := hasSum_int_oddKernel b (mul_pos hβ ht)
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * (α * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * (β * t))‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

theorem theta_product_mellinS (a b α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) (α * t) *
        oddKernel (b : UnitAddCircle) (β * t) : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (α * ((mn.1 : ℝ) + a) ^ 2 + β * ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSumS a b α β hα hβ (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * ((α : ℂ) * ((mn.1 : ℂ) + a) ^ 2 + (β : ℂ) * ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * ((mn.1 : ℂ) + a) ^ 2 * ((α : ℂ) * (t : ℂ))) +
        (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * ((β : ℂ) * (t : ℂ))) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp


/- 36a1 block 1: x = 6n+1, y = 2m. Summability by comparison with the square lattice (x^2+3y^2 >= x^2+y^2). -/
theorem c36_form_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + 3 * ((v 1 : ℝ)) ^ 2) ^ σ := by
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (lattice_summable hσ)
  by_cases h0 : (v 0 : ℝ) = 0
  · simp [h0]
  · have hp : 0 < ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2 := by positivity
    apply div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hp σ)
    exact Real.rpow_le_rpow hp.le (by nlinarith [sq_nonneg ((v 1 : ℝ))]) (by linarith)

theorem c36_block1_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 1 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 1, 2 * mn.1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


theorem c36_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + 3 * y ^ 2) (s : ℂ) :
    ((x / 6 : ℝ) : ℂ) / ((Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrw : Real.pi * (36 * (x / 6) ^ 2 + 12 * (y / 2) ^ 2) = Real.pi * (x ^ 2 + 3 * y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + 3 * y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

lemma c36_lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 1 : ℤ) : ℝ)| / ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 0) ^ 2 + 36 * ((n : ℝ) + 1 / 6) ^ 2) =
      Real.pi * ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 6 : ℝ) : ℂ)‖ = |((6 * n + 1 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 6 = (6 * n + 1) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 6 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * ((mn.2 : ℝ) + 1 / 6) ^ 2)) ^ s.re := by
    have := ((c36_block1_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat1_norm_term]
  have h := theta_product_mellinS 0 (1 / 6) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 1 : ℤ) : ℝ)) (((2 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 6) = ((6 * mn.2 + 1 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 0) ^ 2 + 36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 1 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

theorem c36_block2_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun mn : ℤ × ℤ => |((6 * mn.2 + 4 : ℤ) : ℝ)| /
      ((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![6 * mn.2 + 4, 2 * mn.1 + 1]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (c36_form_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this

lemma c36_lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ / (Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2)) ^ σ =
      Real.pi ^ (-σ) / 6 *
        (|((6 * n + 4 : ℤ) : ℝ)| / ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (12 * ((m : ℝ) + 1 / 2) ^ 2 + 36 * ((n : ℝ) + 2 / 3) ^ 2) =
      Real.pi * ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 2 / 3 : ℝ) : ℂ)‖ = |((6 * n + 4 : ℤ) : ℝ)| / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 2 / 3 = (6 * n + 4) / 6 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : Real.pi ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((6 * n + 4 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (6 * n + 4 : ℤ) ≠ 0 by omega)
    have : 0 < (((6 * n + 4 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((2 * m + 1 : ℤ) : ℝ))]
  · have h2 : ((((6 * n + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * m + 1 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem c36_lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s) *
        ((((6 * mn.2 + 4 : ℤ) : ℝ) : ℂ) /
          (((((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 2 / 3 : ℝ) : ℂ)‖ /
      (Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * ((mn.2 : ℝ) + 2 / 3) ^ 2)) ^ s.re := by
    have := ((c36_block2_summable hs).mul_left (Real.pi ^ (-s.re) / 6))
    refine this.congr fun mn => ?_
    rw [c36_lat2_norm_term]
  have h := theta_product_mellinS (1 / 2) (2 / 3) 12 36 (by norm_num) (by norm_num) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((6 * mn.2 + 4 : ℤ) : ℝ)) ^ 2 + 3 * (((2 * mn.1 + 1 : ℤ) : ℝ)) ^ 2 := by
    have : ((6 * mn.2 + 4 : ℤ) : ℝ) ≠ 0 := by
      have : (6 * mn.2 + 4 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := c36_term_scale (((6 * mn.2 + 4 : ℤ) : ℝ)) (((2 * mn.1 + 1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 2 / 3) = ((6 * mn.2 + 4 : ℤ) : ℝ) / 6 := by push_cast; ring
  have e2 : Real.pi * (12 * ((mn.1 : ℝ) + 1 / 2) ^ 2 + 36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2) =
      Real.pi * (36 * (((6 * mn.2 + 4 : ℤ) : ℝ) / 6) ^ 2 + 12 * (((2 * mn.1 + 1 : ℤ) : ℝ) / 2) ^ 2) := by
    push_cast; ring
  rw [e1, e2, mul_div_assoc]

#print axioms c36_lat2_mellin

#print axioms c36_lat2_mellin
