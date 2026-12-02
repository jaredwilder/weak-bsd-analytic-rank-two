import Mathlib
/-! e5p_bridge: a general self-dual eps = -1 weight-2 WeakFEPair from any real kernel with the
    functional equation F(1/x) = -x^2 F(x) and exponential decay, plus the log-moment integrability. -/
open Filter Asymptotics MeasureTheory Set Real

theorem kernel_top_bigO (F : ℝ → ℝ) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) (r : ℝ) :
    (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x : ℝ => x ^ r) := by
  have h1 : (fun x : ℝ => ((F x : ℂ) - 0)) =O[atTop] (fun x => F x) := by
    refine IsBigO.of_bound 1 (Eventually.of_forall fun x => ?_)
    simp [Complex.norm_real]
  exact h1.trans (hdec.trans (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO)

noncomputable def selfDualPair (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) : WeakFEPair ℂ where
  f x := (F x : ℂ)
  g x := (F x : ℂ)
  k := 2
  ε := -1
  f₀ := 0
  g₀ := 0
  hf_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn hcont).locallyIntegrableOn measurableSet_Ioi
  hk := by norm_num
  hε := by norm_num
  h_feq x hx := by
    have hx' : (0 : ℝ) < x := hx
    rw [hFE x hx', smul_eq_mul, show (x ^ (2 : ℝ)) = x ^ (2 : ℕ) by norm_cast]
    push_cast; ring
  hf_top r := kernel_top_bigO F hc hdec r
  hg_top r := kernel_top_bigO F hc hdec r

theorem selfDualPair_f (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    (selfDualPair F hcont hFE hc hdec).g = (selfDualPair F hcont hFE hc hdec).f ∧
    (selfDualPair F hcont hFE hc hdec).f₀ = 0 ∧ (selfDualPair F hcont hFE hc hdec).g₀ = 0 ∧
    (selfDualPair F hcont hFE hc hdec).k = 2 ∧ (selfDualPair F hcont hFE hc hdec).ε = -1 ∧
    ∀ x, (selfDualPair F hcont hFE hc hdec).f x = (F x : ℂ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem logF_integrableOn_Ioi_one (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0)) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 1) := by
  have hco : ContinuousOn (fun t => Real.log t * F t) (Ici 1) := by
    refine ContinuousOn.mul ?_ (hcont.mono fun x (hx : 1 ≤ x) => show 0 < x by linarith)
    exact Real.continuousOn_log.mono fun x (hx : 1 ≤ x) => by
      simp only [mem_compl_iff, mem_singleton_iff]; linarith
  refine integrable_of_isBigO_exp_neg (b := c / 2) (by linarith) hco ?_
  have hl : (fun t => Real.log t) =O[atTop] (fun t => Real.exp (c / 2 * t)) :=
    isLittleO_log_id_atTop.isBigO.trans
      (((isLittleO_pow_exp_pos_mul_atTop 1 (by linarith : 0 < c / 2)).isBigO).congr_left fun t => pow_one t)
  refine (hl.mul hdec).congr_right fun t => ?_
  rw [← Real.exp_add]; ring_nf

theorem logF_integrableOn (F : ℝ → ℝ) (hcont : ContinuousOn F (Ioi 0))
    (hFE : ∀ x : ℝ, 0 < x → F (1 / x) = -(x ^ 2) * F x) {c : ℝ} (hc : 0 < c)
    (hdec : (fun x => F x) =O[atTop] (fun x => Real.exp (-c * x))) :
    IntegrableOn (fun t => Real.log t * F t) (Ioi 0) := by
  set g : ℝ → ℝ := fun t => Real.log t * F t with hg
  have hi1 := logF_integrableOn_Ioi_one F hcont hc hdec
  set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator g with hh
  have hhI : IntegrableOn h (Ioi 0) := by
    have : Integrable h := (integrable_indicator_iff measurableSet_Ioi).2 hi1
    exact this.integrableOn
  have ht := (integrableOn_Ioi_comp_rpow_iff' h (p := -1) (by norm_num)).2 hhI
  have hlow : IntegrableOn g (Ioc 0 1) := by
    have ht' : IntegrableOn (fun x : ℝ => x ^ ((-1 : ℝ) - 1) • h (x ^ (-1 : ℝ))) (Ioc 0 1) :=
      ht.mono_set Ioc_subset_Ioi_self
    refine ht'.congr_fun (fun x hx => ?_) measurableSet_Ioc
    obtain ⟨hx0, hx1⟩ := hx
    have hinv : x ^ (-1 : ℝ) = 1 / x := by rw [Real.rpow_neg_one, one_div]
    have hp : x ^ ((-1 : ℝ) - 1) = 1 / x ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -(2 : ℕ) by norm_num, Real.rpow_neg hx0.le, Real.rpow_natCast, one_div]
    simp only [smul_eq_mul, hinv, hp, hh, hg]
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · simp
    · have hm : (1 / x) ∈ Ioi (1 : ℝ) := by
        show 1 < 1 / x; rw [lt_div_iff₀ hx0]; linarith
      rw [Set.indicator_of_mem hm, hFE x hx0, one_div x, Real.log_inv]
      have : x ^ 2 ≠ 0 := by positivity
      field_simp
  have := hlow.union hi1
  rwa [Ioc_union_Ioi_eq_Ioi zero_le_one] at this

#print axioms selfDualPair_f
#print axioms logF_integrableOn
