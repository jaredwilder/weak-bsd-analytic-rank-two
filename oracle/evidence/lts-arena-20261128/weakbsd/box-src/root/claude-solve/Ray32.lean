import Mathlib
/-! mod32 shot 1: f32 = η(4z)²η(8z)². T-law, Fricke law, and the 12th power is weight-24 modular for all of
Γ0(8) (hence Γ0(32)), via Mathlib's level-one Δ = η^24. -/

open Complex ModularForm MatrixGroups
open UpperHalfPlane hiding I
open scoped Real

noncomputable def f32 (z : ℂ) : ℂ := η (4 * z) ^ 2 * η (8 * z) ^ 2

/-- η^24 is weight-12 invariant under every SL(2,ℤ) element (Mathlib Δ, S + T generators). -/
theorem eta24_SL (A : SL(2, ℤ)) (τ : ℍ) :
    η ((A • τ : ℍ) : ℂ) ^ 24 = denom (A : GL (Fin 2) ℝ) τ ^ 12 * η (τ : ℂ) ^ 24 := by
  have h := congr_fun (SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
    discriminant_T_invariant A) τ
  rw [SL_slash_apply] at h
  have hd : denom (A : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ _
  simp only [discriminant] at h
  rw [← h, zpow_neg, show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- Integer-entry form: ad - bc = 1, Im z > 0. -/
theorem eta24_mat (a b c d : ℤ) (hdet : a * d - b * c = 1) (z : ℂ) (hz : 0 < z.im) :
    η ((a * z + b) / (c * z + d)) ^ 24 = (c * z + d) ^ 12 * η z ^ 24 := by
  let A : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of]; linarith⟩
  have h := eta24_SL A ⟨z, hz⟩
  have hc := coe_specialLinearGroup_apply A ⟨z, hz⟩
  rw [hc] at h
  have e10 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
      = (c : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  have e11 : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
      = (d : ℝ) := by
    first
    | rfl
    | simp [A, Matrix.SpecialLinearGroup.map]
  simp only [denom, Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.toGL]
    at h
  simp [A] at h
  rw [e10, e11] at h
  simpa using h


theorem f32_contAt (w : ℂ) (hw : 0 < w.im) : ContinuousAt f32 w := by
  have h4 : (4 * w) ∈ upperHalfPlaneSet := by show 0 < (4 * w).im; simp; linarith
  have h8 : (8 * w) ∈ upperHalfPlaneSet := by show 0 < (8 * w).im; simp; linarith
  have c4 : ContinuousAt (fun z : ℂ => η (4 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h4).continuousAt.comp (by fun_prop)
  have c8 : ContinuousAt (fun z : ℂ => η (8 * z)) w :=
    (differentiableAt_eta_of_mem_upperHalfPlaneSet h8).continuousAt.comp (by fun_prop)
  unfold f32
  exact (c4.pow 2).mul (c8.pow 2)


/-! ## Target 2: the vertical ray integral of f32 converges at every rational cusp. -/

theorem prod_bound (q : ℂ) (hq : ‖q‖ ≤ 1 / 2) :
    ‖∏' n : ℕ, (1 - q ^ (n + 1))‖ ≤ Real.exp 2 := by
  have hm := (multipliable_one_sub_pow (by linarith : ‖q‖ < 1)).hasProd
  refine le_of_tendsto' ((continuous_norm.tendsto _).comp hm) (fun s => ?_)
  simp only [Function.comp]
  have hfac : ∀ n ∈ s, ‖(1 : ℂ) - q ^ (n + 1)‖ ≤ Real.exp (((1 : ℝ) / 2) ^ n) := by
    intro n _
    have h1 : ‖(1 : ℂ) - q ^ (n + 1)‖ ≤ 1 + ‖q‖ ^ (n + 1) := by
      calc _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (n + 1)‖ := norm_sub_le _ _
        _ = 1 + ‖q‖ ^ (n + 1) := by rw [norm_pow]; simp
    have h2 : ‖q‖ ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) hq _
    have h3 : ((1 : ℝ) / 2) ^ (n + 1) ≤ ((1 : ℝ) / 2) ^ n := by
      rw [pow_succ]; have : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      nlinarith
    have h4 := Real.add_one_le_exp (((1 : ℝ) / 2) ^ n)
    linarith
  have hsum : ∑ n ∈ s, ((1 : ℝ) / 2) ^ n ≤ 2 := by
    have h := summable_geometric_two.sum_le_tsum s (fun _ _ => by positivity)
    rwa [tsum_geometric_two] at h
  calc ‖∏ n ∈ s, ((1 : ℂ) - q ^ (n + 1))‖ ≤ ∏ n ∈ s, ‖(1 : ℂ) - q ^ (n + 1)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ n ∈ s, Real.exp (((1 : ℝ) / 2) ^ n) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _) hfac
    _ = Real.exp (∑ n ∈ s, ((1 : ℝ) / 2) ^ n) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp 2 := Real.exp_le_exp.mpr hsum

/-- Decay of η at the cusp ∞: for Im w ≥ 1, ‖η w‖ ≤ e² e^{-π Im w / 12}. -/
theorem eta_norm_le (w : ℂ) (hw : 1 ≤ w.im) :
    ‖η w‖ ≤ Real.exp 2 * Real.exp (-π * w.im / 12) := by
  have hq : ‖Function.Periodic.qParam 1 w‖ ≤ 1 / 2 := by
    rw [Function.Periodic.norm_qParam]
    have e1 := Real.add_one_le_exp 1
    have h1 : Real.exp (-2 * π * w.im / 1) ≤ Real.exp (-1) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_gt_three])
    rw [Real.exp_neg] at h1
    have h2 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hp := prod_bound _ hq
  simp only [ModularForm.eta, ModularForm.eta_q]
  rw [norm_mul, Function.Periodic.norm_qParam, mul_comm (Real.exp 2)]
  have e : Real.exp (-2 * π * w.im / 24) = Real.exp (-π * w.im / 12) := by congr 1; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

theorem eta24_le (w : ℂ) (hw : 1 ≤ w.im) : ‖η w‖ ^ 24 ≤ Real.exp 48 * Real.exp (-w.im) := by
  calc ‖η w‖ ^ 24 ≤ (Real.exp 2 * Real.exp (-π * w.im / 12)) ^ 24 :=
        pow_le_pow_left₀ (norm_nonneg _) (eta_norm_le w hw) 24
    _ = Real.exp ((24 : ℕ) * (2 + -π * w.im / 12)) := by
        rw [Real.exp_nat_mul, Real.exp_add]
    _ ≤ Real.exp (48 + -w.im) := Real.exp_le_exp.mpr (by push_cast; nlinarith [Real.pi_gt_three])
    _ = Real.exp 48 * Real.exp (-w.im) := Real.exp_add _ _

theorem mob_cusp (A B P Q s : ℂ) (hQ : Q ≠ 0) (hs : s ≠ 0) (hk : A * P + B * Q = -1) :
    (A * (P / Q + I * s) + B) / (Q * (P / Q + I * s) + -P) = A / Q + I / (Q ^ 2 * s) := by
  have h1 : Q * (P / Q + I * s) + -P = Q * I * s := by field_simp; ring
  have hne : Q * I * s ≠ 0 := by simp [hQ, hs, I_ne_zero]
  rw [h1, div_eq_iff hne]
  have h2 : (A / Q + I / (Q ^ 2 * s)) * (Q * I * s) = A * I * s + I ^ 2 / Q := by
    field_simp <;> ring
  rw [h2, I_sq]
  have hB : B = (-1 - A * P) / Q := by field_simp; linear_combination hk
  rw [hB]; field_simp; ring

/-- Bounded η^24 near every rational cusp, on a short vertical segment. -/
theorem eta24_cusp (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s ≤ δ →
    ‖η ((r : ℂ) + I * s)‖ ^ 24 ≤ M := by
  set p : ℤ := r.num
  set q : ℤ := (r.den : ℤ)
  have hq : (0 : ℤ) < q := by simp [q, r.den_pos]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hcop : IsCoprime p q := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := r.reduced
    simpa [p, q, Int.gcd] using this
  obtain ⟨u, v, huv⟩ := hcop
  have hr : (r : ℂ) = (p : ℂ) / (q : ℂ) := by
    have : (r : ℂ) = ((r.num : ℚ) / (r.den : ℚ) : ℚ) := by rw [Rat.num_div_den]
    rw [this]; push_cast; rfl
  refine ⟨Real.exp 48 * (Nat.factorial 12 : ℝ) * (q : ℝ) ^ 12, 1 / (q : ℝ) ^ 2, by positivity, ?_⟩
  intro s hs hsd
  have hdet : (-u) * (-p) - (-v) * q = 1 := by linear_combination huv
  have hw : 0 < ((r : ℂ) + I * s).im := by simp [hs]
  have E := eta24_mat (-u) (-v) q (-p) hdet _ hw
  have hQ : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hk : ((-u : ℤ) : ℂ) * p + ((-v : ℤ) : ℂ) * q = -1 := by
    have : ((-u) * p + (-v) * q : ℤ) = -1 := by linear_combination -huv
    exact_mod_cast this
  have hm := mob_cusp ((-u : ℤ) : ℂ) ((-v : ℤ) : ℂ) p q s hQ hs0 hk
  have hd : (((-p : ℤ)) : ℂ) = -(p : ℂ) := by push_cast; ring
  rw [hd, hr, hm] at E
  have hcz : (q : ℂ) * ((p : ℂ) / q + I * s) + -(p : ℂ) = (q : ℂ) * I * s := by field_simp; ring
  rw [hcz] at E
  set W : ℂ := ((-u : ℤ) : ℂ) / q + I / ((q : ℂ) ^ 2 * s)
  have hWim : W.im = 1 / ((q : ℝ) ^ 2 * s) := by
    have : W = (((-u : ℤ) : ℝ) / (q : ℝ) : ℝ) + I * ((1 / ((q : ℝ) ^ 2 * s) : ℝ) : ℂ) := by
      simp only [W]; push_cast; field_simp
    rw [this, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hY : 1 ≤ W.im := by
    rw [hWim, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ (by positivity : (0:ℝ) < (q:ℝ) ^ 2)).mp hsd
    linarith
  have hb := eta24_le W hY
  have hn := congrArg norm E
  simp only [norm_pow, norm_mul, Complex.norm_I] at hn
  have hqn : ‖(q : ℂ)‖ = q := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hqR]
  have hsn : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [hqn, hsn, mul_one] at hn
  set Y : ℝ := 1 / ((q : ℝ) ^ 2 * s)
  have hYp : 0 < Y := by positivity
  have hf := Real.pow_div_factorial_le_exp Y hYp.le 12
  have hexp : Real.exp (-Y) ≤ (Nat.factorial 12 : ℝ) / Y ^ 12 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos Y) (pow_pos hYp 12)]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < (Nat.factorial 12 : ℝ))] at hf
    linarith
  have hqs : 0 < (q : ℝ) * s := by positivity
  have key : ((q : ℝ) * s) ^ 12 * ‖η ((p : ℂ) / q + I * s)‖ ^ 24 ≤
      ((q : ℝ) * s) ^ 12 * (Real.exp 48 * (Nat.factorial 12 : ℝ) * (q : ℝ) ^ 12) := by
    rw [← hn]
    calc _ ≤ Real.exp 48 * Real.exp (-W.im) := hb
      _ ≤ Real.exp 48 * ((Nat.factorial 12 : ℝ) / Y ^ 12) := by
          rw [hWim]; exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
      _ = _ := by simp only [Y]; field_simp
  rw [hr]
  exact le_of_mul_le_mul_left key (by positivity)

theorem f32_ray_bound_small (r : ℚ) : ∃ M δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ‖f32 ((r : ℂ) + I * t)‖ ≤ M := by
  obtain ⟨M4, d4, hd4, h4⟩ := eta24_cusp (4 * r)
  obtain ⟨M8, d8, hd8, h8⟩ := eta24_cusp (8 * r)
  refine ⟨max 1 (M4 * M8), min (d4 / 4) (d8 / 8), by positivity, fun t ht htd => ?_⟩
  have a4 := h4 (4 * t) (by positivity) (by have := min_le_left (d4/4) (d8/8); linarith)
  have a8 := h8 (8 * t) (by positivity) (by have := min_le_right (d4/4) (d8/8); linarith)
  have e4 : (((4 * r : ℚ)) : ℂ) + I * ((4 * t : ℝ) : ℂ) = 4 * ((r : ℂ) + I * t) := by push_cast; ring
  have e8 : (((8 * r : ℚ)) : ℂ) + I * ((8 * t : ℝ) : ℂ) = 8 * ((r : ℂ) + I * t) := by push_cast; ring
  rw [e4] at a4; rw [e8] at a8
  have h12 : ‖f32 ((r : ℂ) + I * t)‖ ^ 12 ≤ M4 * M8 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    exact mul_le_mul a4 a8 (by positivity) (le_trans (by positivity) a4)
  by_cases hx : ‖f32 ((r : ℂ) + I * t)‖ ≤ 1
  · exact le_trans hx (le_max_left _ _)
  · push_neg at hx
    exact le_trans (le_trans (le_self_pow₀ hx.le (by norm_num)) h12) (le_max_right _ _)

theorem f32_ray_bound_large (r : ℚ) (t : ℝ) (ht : 1 ≤ t) :
    ‖f32 ((r : ℂ) + I * t)‖ ≤ Real.exp 8 * Real.exp (-t) := by
  have a4 := eta24_le (4 * ((r : ℂ) + I * t)) (by simp; linarith)
  have a8 := eta24_le (8 * ((r : ℂ) + I * t)) (by simp; linarith)
  have i4 : (4 * ((r : ℂ) + I * t)).im = 4 * t := by simp
  have i8 : (8 * ((r : ℂ) + I * t)).im = 8 * t := by simp
  rw [i4] at a4; rw [i8] at a8
  have h12 : ‖f32 ((r : ℂ) + I * t)‖ ^ 12 ≤ (Real.exp 8 * Real.exp (-t)) ^ 12 := by
    unfold f32
    rw [norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul]
    calc _ ≤ (Real.exp 48 * Real.exp (-(4 * t))) * (Real.exp 48 * Real.exp (-(8 * t))) :=
          mul_le_mul a4 a8 (by positivity) (by positivity)
      _ = (Real.exp 8 * Real.exp (-t)) ^ 12 := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h12

theorem f32_ray_contOn (r : ℚ) : ContinuousOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 0) := by
  intro t ht
  have hc : ContinuousAt (fun t : ℝ => (r : ℂ) + I * t) t := by fun_prop
  have him : 0 < ((r : ℂ) + I * t).im := by simpa using ht
  exact (ContinuousAt.comp (f := fun t : ℝ => (r : ℂ) + I * t) (f32_contAt _ him) hc).continuousWithinAt

/-- **Target 2.** The vertical ray integral of f32 converges at every rational cusp. -/
theorem f32_ray_integrable (r : ℚ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 0) := by
  obtain ⟨M, δ, hδ, hM⟩ := f32_ray_bound_small r
  set d := min δ 1
  have hd : 0 < d := by positivity
  have hcont := f32_ray_contOn r
  obtain ⟨K, hK⟩ := (isCompact_Icc : IsCompact (Set.Icc d 1)).exists_bound_of_continuousOn
    (hcont.mono (fun x hx => lt_of_lt_of_le hd hx.1))
  have hA : MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioc 0 1) := by
    refine ⟨(hcont.mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc,
      MeasureTheory.HasFiniteIntegral.restrict_of_bounded (C := max M K) measure_Ioc_lt_top ?_⟩
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    by_cases h : t ≤ d
    · exact le_trans (hM t ht.1 (le_trans h (min_le_left _ _))) (le_max_left _ _)
    · push_neg at h
      exact le_trans (hK t ⟨h.le, ht.2⟩) (le_max_right _ _)
  have hB : MeasureTheory.IntegrableOn (fun t : ℝ => f32 ((r : ℂ) + I * t)) (Set.Ioi 1) := by
    have hg : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp 8 * Real.exp (-1 * t)) (Set.Ioi 1) :=
      (exp_neg_integrableOn_Ioi 1 one_pos).const_mul _
    refine MeasureTheory.Integrable.mono' hg
      ((hcont.mono (fun x (hx : 1 < x) => lt_trans one_pos hx)).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    have := f32_ray_bound_large r t (le_of_lt ht)
    simpa using this
  have := hA.union hB
  rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at this

#print axioms eta24_cusp
#print axioms f32_ray_integrable
