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
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring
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


open HurwitzZeta Filter Asymptotics

lemma isBigO_comp_mul {h : ℝ → ℝ} {c p : ℝ} (hc : 0 < c)
    (H : h =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x)) =O[atTop] fun x => Real.exp (-(p * c) * x) := by
  have ht : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have := H.comp_tendsto ht
  simpa [Function.comp_def, mul_assoc, neg_mul] using this

lemma isBigO_sub_comp_mul {h : ℝ → ℝ} {c p d : ℝ} (hc : 0 < c)
    (H : (fun x => h x - d) =O[atTop] fun x => Real.exp (-p * x)) :
    (fun x => h (c * x) - d) =O[atTop] fun x => Real.exp (-(p * c) * x) :=
  isBigO_comp_mul (h := fun x => h x - d) hc H

noncomputable def cmFEPairS (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) : WeakFEPair ℂ where
  f x := ((evenKernel a (α * x) * oddKernel b (β * x) : ℝ) : ℂ)
  g x := ((α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
      (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) : ℝ) : ℂ)
  k := 2
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn
    (((continuousOn_evenKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hα hx)).mul
      ((continuousOn_oddKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos hβ hx)))).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_const.mul
      (((continuousOn_cosKernel a).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hα) hx)).mul
      ((continuousOn_sinKernel b).comp (continuousOn_const.mul continuousOn_id)
        (fun x (hx : 0 < x) => mul_pos (inv_pos.2 hβ) hx))))).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    simp only [one_mul]
    have e1 : α * (1 / x) = 1 / (α⁻¹ * x) := by field_simp
    have e2 : β * (1 / x) = 1 / (β⁻¹ * x) := by field_simp
    rw [e1, e2, evenKernel_functional_equation, oddKernel_functional_equation, one_div_one_div,
      one_div_one_div]
    have ha : 0 < α⁻¹ * x := by positivity
    have hb : 0 < β⁻¹ * x := by positivity
    have key : 1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by
      rw [Real.div_rpow zero_le_one ha.le, Real.div_rpow zero_le_one hb.le, Real.one_rpow, Real.one_rpow, one_div_one_div, one_div_one_div, Real.mul_rpow (by positivity) hx'.le,
        Real.mul_rpow (by positivity) hx'.le, Real.inv_rpow hα.le, Real.inv_rpow hβ.le,
        ← Real.rpow_neg hα.le, ← Real.rpow_neg hβ.le]
      have : x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) = x ^ (2 : ℝ) := by
        rw [← Real.rpow_add hx']; norm_num
      rw [show -((1 : ℝ) / 2) = -(1 : ℝ) / 2 by ring, show -((3 : ℝ) / 2) = -(3 : ℝ) / 2 by ring]
      calc _ = (x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2)) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2)) := by ring
        _ = _ := by rw [this]
    push_cast
    rw [smul_eq_mul]
    have : (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * cosKernel a (α⁻¹ * x)) *
        (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2) * sinKernel b (β⁻¹ * x)) =
        x ^ (2 : ℝ) * (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2) *
          (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x))) := by
      calc _ = (1 / (1 / (α⁻¹ * x)) ^ ((1 : ℝ) / 2) * (1 / (1 / (β⁻¹ * x)) ^ ((3 : ℝ) / 2))) *
            (cosKernel a (α⁻¹ * x) * sinKernel b (β⁻¹ * x)) := by ring
        _ = _ := by rw [key]; ring
    exact_mod_cast this
  hf_top r := by
    obtain ⟨p, hp, hE⟩ := isBigO_atTop_evenKernel_sub a
    obtain ⟨q, hq, hO⟩ := isBigO_atTop_oddKernel b
    exact decay_mul (bounded_of_sub_exp (mul_pos hp hα) (isBigO_sub_comp_mul hα hE))
      (mul_pos hq hβ) (isBigO_comp_mul hβ hO) r
  hg_top r := by
    obtain ⟨p, hp, hC⟩ := isBigO_atTop_cosKernel_sub a
    obtain ⟨q, hq, hS⟩ := isBigO_atTop_sinKernel b
    have hu := bounded_of_sub_exp (mul_pos hp (inv_pos.2 hα)) (isBigO_sub_comp_mul (inv_pos.2 hα) hC)
    have hv := isBigO_comp_mul (inv_pos.2 hβ) hS
    have hv' := hv.const_mul_left (α ^ (-(1 : ℝ) / 2) * β ^ (-(3 : ℝ) / 2))
    have := decay_mul hu (mul_pos hq (inv_pos.2 hβ)) hv' r
    simpa [mul_comm, mul_left_comm, mul_assoc] using this

theorem cmFEPairS_differentiable (a b : UnitAddCircle) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : ℂ) :
    DifferentiableAt ℂ (cmFEPairS a b α β hα hβ).Λ s :=
  (cmFEPairS a b α β hα hβ).differentiableAt_Λ (Or.inr rfl) (Or.inr rfl)


/- 36a1 completed L-function, CORRECTED argument order (evenKernel a (12x) * oddKernel b (36x)),
   matching C36_kernel_pos and the two block Mellin identities. -/
noncomputable def LambdaC36' (s : ℂ) : ℂ :=
  (cmFEPairS ((0 : ℝ) : UnitAddCircle) ((1 / 6 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s +
  (cmFEPairS ((1 / 2 : ℝ) : UnitAddCircle) ((2 / 3 : ℝ) : UnitAddCircle) 12 36 (by norm_num) (by norm_num)).Λ s

theorem LambdaC36'_differentiable : Differentiable ℂ LambdaC36' := fun s =>
  (cmFEPairS_differentiable _ _ _ _ _ _ s).add (cmFEPairS_differentiable _ _ _ _ _ _ s)

theorem LambdaC36'_eq_mellin (s : ℂ) :
    LambdaC36' s =
      mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
      mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
        HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s := by
  unfold LambdaC36'
  rw [WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl, WeakFEPair.Λ_eq_mellin_of_zero _ rfl rfl]
  rfl


/-! 36a1 normalization identity: lattice sum over x ≡ 1 mod 3, x + y odd, grouped by norm x^2 + 3y^2. -/

def c36 (n : ℕ) : ℤ :=
  ((Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)).sum (fun ab => ab.1)

noncomputable def GnormC36 (s : ℂ) : ℂ := 6 * Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) * (Complex.Gamma s)⁻¹

def NormC (x y : ℤ) : Prop := x % 3 = 1 ∧ (x + y) % 2 = 1

instance (x y : ℤ) : Decidable (NormC x y) := by unfold NormC; infer_instance

def c36S (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n).filter (fun ab =>
      ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ ab.1 % 3 = 1 ∧ (ab.1 + ab.2) % 2 = 1)

lemma c36_def (n : ℕ) : c36 n = (c36S n).sum (fun ab => ab.1) := rfl

lemma c36_bnd {a n : ℤ} (h : a ^ 2 ≤ n) : -n ≤ a ∧ a ≤ n := by
  constructor
  · rcases le_or_gt 0 a with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ -a) (by omega : (0:ℤ) ≤ -a - 1)]
  · rcases le_or_gt a 0 with ha | ha
    · nlinarith
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ a) (by omega : (0:ℤ) ≤ a - 1)]

lemma mem_c36S (n : ℕ) (ab : ℤ × ℤ) :
    ab ∈ c36S n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) ∧ NormC ab.1 ab.2 := by
  unfold c36S NormC
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h, hn⟩
    have h1 := c36_bnd (a := ab.1) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.2])
    have h2 := c36_bnd (a := ab.2) (n := (n : ℤ)) (by nlinarith [sq_nonneg ab.1])
    exact ⟨⟨h1, h2⟩, h, hn⟩

lemma c36_zero : c36 0 = 0 := by decide

noncomputable def latC (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if NormC ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + 3 * ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latNC (ab : ℤ × ℤ) : ℕ := (ab.1 ^ 2 + 3 * ab.2 ^ 2).toNat

lemma latNC_eq {ab : ℤ × ℤ} {n : ℕ} : latNC ab = n ↔ ab.1 ^ 2 + 3 * ab.2 ^ 2 = (n : ℤ) := by
  unfold latNC
  have h0 : 0 ≤ ab.1 ^ 2 + 3 * ab.2 ^ 2 := by positivity
  generalize ab.1 ^ 2 + 3 * ab.2 ^ 2 = t at *
  omega

theorem c36_fiber_tsum (s : ℂ) (n : ℕ) :
    ∑' b : (latNC ⁻¹' {n} : Set (ℤ × ℤ)), latC s b = LSeries.term (fun m => (c36 m : ℂ)) s n := by
  rw [tsum_subtype (latNC ⁻¹' {n}) (latC s)]
  rw [tsum_eq_sum (s := c36S n)]
  · have hsum : ∑ b ∈ c36S n, (latNC ⁻¹' {n}).indicator (latC s) b
        = ∑ b ∈ c36S n, (b.1 : ℂ) / (n : ℂ) ^ s := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [mem_c36S] at hb
      have hin : b ∈ latNC ⁻¹' {n} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact latNC_eq.mpr hb.1
      rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_pos hb.2, hb.1, Int.cast_natCast]
    rw [hsum, ← Finset.sum_div]
    have hc' : ((c36 n : ℤ) : ℂ) = ∑ b ∈ c36S n, (b.1 : ℂ) := by rw [c36_def, Int.cast_sum]
    rw [LSeries.term_def]
    split_ifs with hn
    · subst hn
      rw [← hc', c36_zero]; simp
    · rw [hc']
  · intro b hb
    by_cases hin : b ∈ latNC ⁻¹' {n}
    · rw [Set.indicator_of_mem hin]
      unfold latC
      rw [if_neg]
      intro hN; apply hb; rw [mem_c36S]
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hin
      exact ⟨latNC_eq.mp hin, hN⟩
    · simp [Set.indicator, hin]

theorem lseries_c36_eq {s : ℂ} (hs : Summable (latC s)) :
    LSeries (fun m => (c36 m : ℂ)) s = ∑' ab, latC s ab := by
  have h := hs.hasSum.tsum_fiberwise latNC
  simp only [c36_fiber_tsum] at h
  exact h.tsum_eq

def latEmbC : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (6 * mn.2 + 1, 2 * mn.1)) (fun mn => (6 * mn.2 + 4, 2 * mn.1 + 1))

theorem latEmbC_injective : Function.Injective latEmbC := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmbC, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latC_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmbC) : latC s ab = 0 := by
  unfold latC
  rw [if_neg]
  rintro ⟨h1, h2⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2
  by_cases hy : y % 2 = 0
  · exact ⟨Sum.inl (y / 2, (x - 1) / 6), by simp [latEmbC]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 1) / 2, (x - 4) / 6), by simp [latEmbC]; constructor <;> omega⟩

theorem latC_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1)) B) :
    HasSum (latC s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 1, 2 * mn.1))
      (fun mn : ℤ × ℤ => latC s (6 * mn.2 + 4, 2 * mn.1 + 1))) (A + B) := HasSum.sum hA hB
  rw [← latEmbC_injective.hasSum_iff (latC_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

lemma latC_term (s : ℂ) (x y : ℤ) (hN : NormC x y) :
    latC s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + 3 * ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latC; rw [if_pos hN]; push_cast; ring_nf

theorem latC_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latC s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((1 / 6 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) (12 * t) *
          HurwitzZeta.oddKernel ((2 / 3 : ℝ) : UnitAddCircle) (36 * t) : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')
  set K := Complex.Gamma s * ((1 / 6 : ℂ) * ((Real.pi : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latC_hasSum_of_parts s ?_ ?_
  · refine ((c36_lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((c36_lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latC_term s _ _ (by unfold NormC; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]

theorem C36_hB {s : ℂ} (hs : 3 / 2 < s.re) :
    LambdaC36' s * GnormC36 s = LSeries (fun n => (c36 n : ℂ)) s := by
  have H := latC_hasSum_mellin hs
  rw [lseries_c36_eq H.summable, H.tsum_eq, LambdaC36'_eq_mellin]
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hq : ((Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hexp : Complex.exp (Complex.log ((Real.pi : ℝ) : ℂ) * s) = ((Real.pi : ℝ) : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero hq]
  have hps : ((Real.pi : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  unfold GnormC36
  rw [hexp, Complex.cpow_neg]
  rw [div_eq_mul_inv]; congr 1; rw [mul_inv, mul_inv, inv_inv]; ring

#print axioms C36_hB
