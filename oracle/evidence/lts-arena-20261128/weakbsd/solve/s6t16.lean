import Mathlib
/-! /solve run 6 step 4 (/thinkbigger): hB link 1 - the theta product as ONE double lattice sum. -/
open HurwitzZeta

theorem theta_product_hasSum (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun mn : ℤ × ℤ => Real.exp (-Real.pi * ((mn.1 : ℝ) + a) ^ 2 * t) *
        (((mn.2 : ℝ) + b) * Real.exp (-Real.pi * ((mn.2 : ℝ) + b) ^ 2 * t)))
      (evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t) := by
  have h1 := hasSum_int_evenKernel a ht
  have h2 := hasSum_int_oddKernel b ht
  have s1 : Summable fun n : ℤ => ‖Real.exp (-Real.pi * ((n : ℝ) + a) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h1.summable)
  have s2 : Summable fun n : ℤ => ‖((n : ℝ) + b) * Real.exp (-Real.pi * ((n : ℝ) + b) ^ 2 * t)‖ := by
    simpa [Real.norm_eq_abs] using (summable_abs_iff.2 h2.summable)
  exact h1.mul h2 (summable_mul_of_summable_norm s1 s2)

/-! /solve run 6 step 5 (/jspace): hB link 2 - Mellin of the theta product is the Γ-weighted lattice sum. -/
theorem theta_product_mellin (a b : ℝ) {s : ℂ} (hs : 0 < s.re)
    (hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + b : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ^ s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * (((mn.2 : ℝ) + b : ℝ) : ℂ) /
        ((Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2) : ℝ) : ℂ) ^ s)
      (mellin (fun t => ((evenKernel (a : UnitAddCircle) t * oddKernel (b : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  refine hasSum_mellin (a := fun mn : ℤ × ℤ => (((mn.2 : ℝ) + b : ℝ) : ℂ))
    (p := fun mn : ℤ × ℤ => Real.pi * (((mn.1 : ℝ) + a) ^ 2 + ((mn.2 : ℝ) + b) ^ 2)) ?_ hs ?_ hsum
  · intro mn
    by_cases h : ((mn.2 : ℝ) + b) = 0
    · left; simp [h]
    · right
      have : 0 < ((mn.2 : ℝ) + b) ^ 2 := by positivity
      have : 0 ≤ ((mn.1 : ℝ) + a) ^ 2 := sq_nonneg _
      positivity
  · intro t ht
    have h := (theta_product_hasSum a b (t := t) ht)
    have h' := (Complex.ofRealCLM.hasSum h)
    convert h' using 1
    funext mn
    simp only [Complex.ofRealCLM_apply]
    push_cast
    rw [show (-((Real.pi : ℂ) * (((mn.1 : ℂ) + a) ^ 2 + ((mn.2 : ℂ) + b) ^ 2)) * (t : ℂ)) =
      (-(Real.pi : ℂ) * (t : ℂ) * ((mn.1 : ℂ) + a) ^ 2) + (-(Real.pi : ℂ) * ((mn.2 : ℂ) + b) ^ 2 * (t : ℂ)) by ring,
      Complex.exp_add]
    ring
    all_goals first | rfl | simp

/-! /solve run 6 step 7 kbk round 1: the hB summability engine on the integer lattice. -/
open EisensteinSeries

lemma norm_le_sqrt_sumsq (v : Fin 2 → ℤ) :
    ‖v‖ ≤ Real.sqrt (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Int.norm_eq_abs]
  match i with
  | 0 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 1 : ℝ))])
  | 1 => exact Real.abs_le_sqrt (by nlinarith [sq_nonneg ((v 0 : ℝ))])

theorem lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) :
    Summable fun v : Fin 2 → ℤ => |(v 0 : ℝ)| / (((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2) ^ σ := by
  have hk : 2 < 2 * σ - 1 := by linarith
  refine Summable.of_nonneg_of_le (fun v => by positivity) (fun v => ?_) (summable_one_div_norm_rpow hk)
  set Q := ((v 0 : ℝ)) ^ 2 + ((v 1 : ℝ)) ^ 2
  by_cases hv : v = 0
  · subst hv; simp [Q, Real.zero_rpow (by linarith : σ ≠ 0)]
    exact Real.rpow_nonneg le_rfl _
  · have hN : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hsq := norm_le_sqrt_sumsq v
    have hQ : ‖v‖ ^ 2 ≤ Q := by
      have := pow_le_pow_left₀ hN.le hsq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have h0 : |(v 0 : ℝ)| ≤ ‖v‖ := by
      have := norm_le_pi_norm v 0
      rwa [Int.norm_eq_abs] at this
    have hQpos : 0 < Q := lt_of_lt_of_le (by positivity) hQ
    have hQσ : ‖v‖ ^ (2 * σ) ≤ Q ^ σ := by
      rw [show ‖v‖ ^ (2 * σ) = (‖v‖ ^ (2 : ℝ)) ^ σ by
        rw [← Real.rpow_mul hN.le]]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ) (by linarith)
    calc |(v 0 : ℝ)| / Q ^ σ ≤ ‖v‖ / ‖v‖ ^ (2 * σ) :=
          div_le_div₀ hN.le h0 (by positivity) hQσ
      _ = ‖v‖ ^ (-(2 * σ - 1)) := by
          rw [show -(2 * σ - 1) = 1 - 2 * σ by ring, Real.rpow_sub hN, Real.rpow_one]

/-! /solve run 6 step 8 (/thinkbigger): change the unit - the shifted lattice is the integer lattice ×4. -/
theorem shifted_lattice_summable {σ : ℝ} (hσ : 3 / 2 < σ) (r s : ℤ) :
    Summable fun mn : ℤ × ℤ => |((4 * mn.2 + r : ℤ) : ℝ)| /
      ((((4 * mn.2 + r : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + s : ℤ) : ℝ)) ^ 2) ^ σ := by
  let f : ℤ × ℤ → (Fin 2 → ℤ) := fun mn => ![4 * mn.2 + r, 4 * mn.1 + s]
  have hf : Function.Injective f := by
    intro x y h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [f] at h0 h1
    exact Prod.ext (by omega) (by omega)
  have := (lattice_summable hσ).comp_injective hf
  simpa [f, Function.comp_def] using this


/-! /solve run 6 step 9 (/jspace): the constant, term by term. A shifted-lattice Mellin term equals
(1/4)·(π/16)^(-s) times the integer-lattice term - the 1/4 and (π/16) the numeric check found. -/

theorem shifted_term_scale (x y : ℝ) (hx : 0 < x ^ 2 + y ^ 2) (s : ℂ) :
    ((x / 4 : ℝ) : ℂ) / ((Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) : ℝ) : ℂ) ^ s =
      (1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) * ((x : ℂ) / ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hrw : Real.pi * ((y / 4) ^ 2 + (x / 4) ^ 2) = (Real.pi / 16) * (x ^ 2 + y ^ 2) := by ring
  rw [hrw, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hpi.le hx.le, Complex.cpow_neg]
  have h1 : ((Real.pi / 16 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (Complex.ofReal_ne_zero.2 hpi.ne')
  have h2 : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h; exact absurd h.1 (by exact_mod_cast hx.ne')
  field_simp
  push_cast
  ring

/-! /solve run 6 step 10 (/thinkbigger): the FIRST LATTICE's whole Mellin identity, assembled. -/
lemma lat1_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n + 1 : ℤ) : ℝ)| / ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 0) ^ 2 + ((n : ℝ) + 1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + 1 / 4 : ℝ) : ℂ)‖ = |((4 * n + 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + 1 / 4 = (4 * n + 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n + 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n + 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n + 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 0 : ℤ) : ℝ))]
  · have h2 : ((((4 * n + 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 0 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat1_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 + 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + 1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + ((mn.2 : ℝ) + 1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs 1 0).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat1_norm_term]
  have h := theta_product_mellin 0 (1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 + 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 + 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 + 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 + 1 : ℤ) : ℝ)) (((4 * mn.1 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + 1 / 4) = ((4 * mn.2 + 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 0) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 + 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

lemma lat2_norm_term (m n : ℤ) {σ : ℝ} :
    ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ / (Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2)) ^ σ =
      (Real.pi / 16) ^ (-σ) / 4 *
        (|((4 * n - 1 : ℤ) : ℝ)| / ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ) := by
  have hpi : 0 < Real.pi / 16 := by positivity
  have hq : 0 ≤ (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 := by positivity
  have hrw : Real.pi * (((m : ℝ) + 1 / 2) ^ 2 + ((n : ℝ) + -1 / 4) ^ 2) =
      (Real.pi / 16) * ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) := by push_cast; ring
  have habs : ‖(((n : ℝ) + -1 / 4 : ℝ) : ℂ)‖ = |((4 * n - 1 : ℤ) : ℝ)| / 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    push_cast
    rw [show (n : ℝ) + -1 / 4 = (4 * n - 1) / 4 by ring, abs_div]; norm_num
  rw [hrw, habs, Real.mul_rpow hpi.le hq, Real.rpow_neg hpi.le]
  have h1 : (Real.pi / 16) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hpi σ).ne'
  by_cases hq0 : (((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2 = 0
  · exfalso
    have : ((4 * n - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast (show (4 * n - 1 : ℤ) ≠ 0 by omega)
    have : 0 < (((4 * n - 1 : ℤ) : ℝ)) ^ 2 := by positivity
    nlinarith [sq_nonneg (((4 * m + 2 : ℤ) : ℝ))]
  · have h2 : ((((4 * n - 1 : ℤ) : ℝ)) ^ 2 + (((4 * m + 2 : ℤ) : ℝ)) ^ 2) ^ σ ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_of_le_of_ne hq (Ne.symm hq0)) σ).ne'
    field_simp

theorem lat2_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (fun mn : ℤ × ℤ => Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s) *
        ((((4 * mn.2 - 1 : ℤ) : ℝ) : ℂ) /
          (((((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 : ℝ) : ℂ) ^ s)))
      (mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
        HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) := by
  have hsum : Summable fun mn : ℤ × ℤ => ‖(((mn.2 : ℝ) + -1 / 4 : ℝ) : ℂ)‖ /
      (Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + ((mn.2 : ℝ) + -1 / 4) ^ 2)) ^ s.re := by
    have := ((shifted_lattice_summable hs (-1) 2).mul_left ((Real.pi / 16) ^ (-s.re) / 4))
    refine this.congr fun mn => ?_
    rw [lat2_norm_term]; rfl
  have h := theta_product_mellin (1 / 2) (-1 / 4) (by linarith) hsum
  refine h.congr_fun ?_
  intro mn
  have hx : (0 : ℝ) < (((4 * mn.2 - 1 : ℤ) : ℝ)) ^ 2 + (((4 * mn.1 + 2 : ℤ) : ℝ)) ^ 2 := by
    have : ((4 * mn.2 - 1 : ℤ) : ℝ) ≠ 0 := by
      have : (4 * mn.2 - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    positivity
  have key := shifted_term_scale (((4 * mn.2 - 1 : ℤ) : ℝ)) (((4 * mn.1 + 2 : ℤ) : ℝ)) hx s
  rw [← key]
  have e1 : ((mn.2 : ℝ) + -1 / 4) = ((4 * mn.2 - 1 : ℤ) : ℝ) / 4 := by push_cast; ring
  have e2 : Real.pi * (((mn.1 : ℝ) + 1 / 2) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) =
      Real.pi * ((((4 * mn.1 + 2 : ℤ) : ℝ) / 4) ^ 2 + (((4 * mn.2 - 1 : ℤ) : ℝ) / 4) ^ 2) := by push_cast; ring
  rw [e1, e2, mul_div_assoc]

/-! /solve run 6 step 15 (/jspace): the Normd lattice IS the disjoint union of the two scaled lattices.
latF / Normd copied verbatim from race y2. -/

def Normd (x y : ℤ) : Prop := x % 2 = 1 ∧ y % 2 = 0 ∧ (x + y) % 4 = 1
instance (x y : ℤ) : Decidable (Normd x y) := by unfold Normd; infer_instance

noncomputable def latF (s : ℂ) (ab : ℤ × ℤ) : ℂ :=
  if Normd ab.1 ab.2 then (ab.1 : ℂ) / (((ab.1 ^ 2 + ab.2 ^ 2 : ℤ) : ℂ)) ^ s else 0

def latEmb : (ℤ × ℤ) ⊕ (ℤ × ℤ) → ℤ × ℤ :=
  Sum.elim (fun mn => (4 * mn.2 + 1, 4 * mn.1)) (fun mn => (4 * mn.2 - 1, 4 * mn.1 + 2))

theorem latEmb_injective : Function.Injective latEmb := by
  rintro (⟨a, b⟩ | ⟨a, b⟩) (⟨c, d⟩ | ⟨c, d⟩) h <;> simp [latEmb, Prod.ext_iff] at h <;>
    first | (congr 1; ext <;> omega) | omega

theorem latF_zero_off (s : ℂ) (ab : ℤ × ℤ) (h : ab ∉ Set.range latEmb) : latF s ab = 0 := by
  unfold latF
  rw [if_neg]
  rintro ⟨h1, h2, h3⟩
  apply h
  obtain ⟨x, y⟩ := ab
  simp only at h1 h2 h3
  by_cases hy : y % 4 = 0
  · exact ⟨Sum.inl (y / 4, (x - 1) / 4), by simp [latEmb]; constructor <;> omega⟩
  · exact ⟨Sum.inr ((y - 2) / 4, (x + 1) / 4), by simp [latEmb]; constructor <;> omega⟩

theorem latF_hasSum_of_parts (s : ℂ) {A B : ℂ}
    (hA : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1)) A)
    (hB : HasSum (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2)) B) :
    HasSum (latF s) (A + B) := by
  have h : HasSum (Sum.elim (fun mn : ℤ × ℤ => latF s (4 * mn.2 + 1, 4 * mn.1))
      (fun mn : ℤ × ℤ => latF s (4 * mn.2 - 1, 4 * mn.1 + 2))) (A + B) := HasSum.sum hA hB
  rw [← latEmb_injective.hasSum_iff (latF_zero_off s)]
  convert h using 1
  funext i
  rcases i with mn | mn <;> rfl

/-! /solve run 6 step 16 (/thinkbigger): hB's arithmetic side - the whole Normd lattice series is the
Λ-Mellin sum divided by Γ(s)·(1/4)·(π/16)^(-s). -/
lemma latF_term (s : ℂ) (x y : ℤ) (hN : Normd x y) :
    latF s (x, y) = ((x : ℝ) : ℂ) / ((((x : ℝ)) ^ 2 + ((y : ℝ)) ^ 2 : ℝ) : ℂ) ^ s := by
  unfold latF; rw [if_pos hN]; push_cast; ring_nf

theorem latF_hasSum_mellin {s : ℂ} (hs : 3 / 2 < s.re) :
    HasSum (latF s)
      ((mellin (fun t => ((HurwitzZeta.evenKernel ((0 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s +
        mellin (fun t => ((HurwitzZeta.evenKernel ((1 / 2 : ℝ) : UnitAddCircle) t *
          HurwitzZeta.oddKernel ((-1 / 4 : ℝ) : UnitAddCircle) t : ℝ) : ℂ)) s) /
        (Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)))) := by
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hc : ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s)) ≠ 0 := by
    refine mul_ne_zero (by norm_num) ?_
    rw [Ne, Complex.cpow_eq_zero_iff]; intro h
    exact absurd h.1 (Complex.ofReal_ne_zero.2 (by positivity))
  set K := Complex.Gamma s * ((1 / 4 : ℂ) * ((Real.pi / 16 : ℝ) : ℂ) ^ (-s))
  have hK : K ≠ 0 := mul_ne_zero hΓ hc
  rw [add_div]
  refine latF_hasSum_of_parts s ?_ ?_
  · refine ((lat1_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
  · refine ((lat2_mellin hs).div_const K).congr_fun ?_
    intro mn
    rw [latF_term s _ _ (by unfold Normd; omega)]
    rw [← mul_assoc, mul_div_cancel_left₀ _ hK]
