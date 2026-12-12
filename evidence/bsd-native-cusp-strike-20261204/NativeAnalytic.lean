import NativeCusp
/-! An all-coefficient modularity route to the native entire L-function.
The only modularity input is the true transformation law, not an
eigenform hypothesis or a finite exceptional Euler ratio. -/
namespace BSDNative
open Complex UpperHalfPlane Filter Matrix.SpecialLinearGroup
open scoped Topology MatrixGroups ModularForm Pointwise
set_option maxHeartbeats 6000000

theorem coeff_bound (E : WeierstrassCurve ℚ) (m : ℕ) :
    ‖LFc E m‖ ≤ (m:ℝ)^2 := by
  have hB := gdc_LF_bound E m
  have hσ : (ArithmeticFunction.sigma 0 m : ℝ) ≤ m := by
    rw [ArithmeticFunction.sigma_zero_apply]
    exact_mod_cast Nat.card_divisors_le_self m
  have hsq : Real.sqrt m ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hn : ‖LFc E m‖ = |((E.LFunction m : ℤ):ℝ)| := by simp [LFc,Complex.norm_intCast]
  rw [hn]
  calc
    _ ≤ (ArithmeticFunction.sigma 0 m:ℝ)*Real.sqrt m := hB
    _ ≤ (m:ℝ)*m := mul_le_mul hσ hsq (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by ring

theorem holo (E : WeierstrassCurve ℚ) : MDifferentiable
    (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) (F E) := by
  have hgd : ∀ r : ℝ, 0 < r → r < 1 →
      DifferentiableOn ℂ (fun q : ℂ => ∑' m : ℕ, LFc E m * q ^ m) (Metric.ball 0 r) := by
    intro r hr0 hr1
    refine differentiableOn_tsum_of_summable_norm (u := fun m : ℕ => (m : ℝ) ^ 2 * r ^ m)
      (summable_pow_mul_geometric_of_norm_lt_one 2 (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1))
      (fun m => ((differentiable_const _).mul (differentiable_pow m)).differentiableOn)
      Metric.isOpen_ball ?_
    intro m q hq
    rw [norm_mul, norm_pow]
    have hq' : ‖q‖ ≤ r := by
      have := Metric.mem_ball.mp hq
      rw [dist_zero_right] at this
      exact this.le
    exact mul_le_mul (coeff_bound E m) (pow_le_pow_left₀ (norm_nonneg _) hq' m) (by positivity) (by positivity)
  refine UpperHalfPlane.mdifferentiable_iff.mpr (fun z hz => ?_)
  have hz' : 0 < z.im := hz
  have hqz : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    rw [Function.Periodic.norm_qParam]
    apply Real.exp_lt_one_iff.mpr
    rw [div_one]
    nlinarith [mul_pos Real.pi_pos hz']
  have hr0 : 0 < (‖Function.Periodic.qParam 1 z‖ + 1) / 2 := by positivity
  have hr1 : (‖Function.Periodic.qParam 1 z‖ + 1) / 2 < 1 := by linarith
  have hgz : DifferentiableAt ℂ (fun q : ℂ => ∑' m : ℕ, LFc E m * q ^ m) (Function.Periodic.qParam 1 z) :=
    (hgd _ hr0 hr1).differentiableAt (Metric.isOpen_ball.mem_nhds (by rw [Metric.mem_ball, dist_zero_right]; linarith))
  have hcomp : DifferentiableAt ℂ
      ((fun q : ℂ => ∑' m : ℕ, LFc E m * q ^ m) ∘ Function.Periodic.qParam 1) z :=
    hgz.comp z (Function.Periodic.differentiable_qParam.differentiableAt)
  refine (hcomp.congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz'] with w hw
  simp [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw,F]

def SlashLaw (E : WeierstrassCurve ℚ) (N : ℕ+) : Prop :=
  ∀ g ∈ Subgroup.map (mapGL ℝ) (CongruenceSubgroup.Gamma0 (N:ℕ)),
    F E ∣[(2:ℤ)] g = F E

noncomputable def nativeCusp (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ+) (hs : SlashLaw E N) :
    CuspForm (CongruenceSubgroup.Gamma0 (N:ℕ)) 2 where
  toFun := F E
  slash_action_eq' := hs
  holo' := holo E
  zero_at_cusps' hc := all_cusps_of_invariance E N hs hc

theorem native_coeff (E : WeierstrassCurve ℚ) [E.IsElliptic] (N : ℕ+) (hs : SlashLaw E N) (n : ℕ) :
    (qExpansion 1 (nativeCusp E N hs : UpperHalfPlane → ℂ)).coeff n = LFc E n := by
  symm
  apply ModularFormClass.qExpansion_coeff_unique (h := 1) (by norm_num)
  · simp
  · intro z
    change HasSum (fun m => LFc E m • (Function.Periodic.qParam 1 (z:ℂ))^m) (F E z)
    simpa only [smul_eq_mul,F] using (q_summable E z).hasSum

theorem entire_of_slashLaw (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ+) (hs : SlashLaw E N) :
    HasseWeil.HasAnalyticContinuation E (ModularForm.L (by norm_num : (0:ℤ)<2) (nativeCusp E N hs)) := by
  let f := nativeCusp E N hs
  let L := ModularForm.L (by norm_num : (0:ℤ)<2) f
  have hd : Differentiable ℂ L := CuspForm.differentiable_L (by norm_num) f
  refine ⟨fun s => hd.analyticAt s,?_⟩
  have hlarge : ∀ s : ℂ, 2 < s.re → L s = E.LSeries s := by
    intro s h
    have hh := (CuspForm.hasSum_L (by norm_num : (0:ℤ)<2) f (s:=s) (by push_cast; linarith)).tsum_eq
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0] at hh
    simp only [Complex.ofReal_one,Complex.one_cpow,one_mul] at hh
    change (∑' b : ℕ, (qExpansion 1 (nativeCusp E N hs : UpperHalfPlane → ℂ)).coeff b / (b:ℂ)^s) = L s at hh
    simp_rw [native_coeff E N hs] at hh
    rw [← hh]
    unfold WeierstrassCurve.LSeries LSeries
    apply tsum_congr
    intro n
    by_cases hn : n=0
    · subst n; simp [a_zero,LSeries.term]
    · simp [LSeries.term,hn,LFc]
  have hAnaL : AnalyticOnNhd ℂ L {t : ℂ | 3/2 < t.re} := fun z _ => hd.analyticAt z
  have habs : LSeries.abscissaOfAbsConv (Int.cast ∘ ⇑(WeierstrassCurve.LFunction E)) ≤ ((3/2:ℝ):EReal) := by
    apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro y hy
    exact LFc_summable E (y:ℂ) (by simpa using hy)
  have hAnaE : AnalyticOnNhd ℂ (fun t => E.LSeries t) {t : ℂ | 3/2 < t.re} := by
    intro t ht
    exact LSeries_analyticOnNhd _ t (habs.trans_lt (by exact_mod_cast ht))
  have heq := hAnaL.eqOn_of_preconnected_of_eventuallyEq hAnaE (convex_halfSpace_re_gt (3/2)).isPreconnected
      (z₀:=3) (by norm_num)
      (Filter.eventuallyEq_of_mem (IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) (by norm_num)) (fun t ht => hlarge t ht))
  intro s h
  exact heq h

#print axioms holo
#print axioms nativeCusp
#print axioms native_coeff
#print axioms entire_of_slashLaw
end BSDNative
