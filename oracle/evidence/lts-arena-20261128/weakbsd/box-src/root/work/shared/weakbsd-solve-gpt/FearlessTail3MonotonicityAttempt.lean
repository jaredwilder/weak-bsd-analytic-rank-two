import FearlessSeriesBracket
namespace FearlessTail3
open FearlessExplicit2605 FearlessExplicitClose FearlessSeriesBracket MeasureTheory Set Real Finset
set_option maxHeartbeats 10000000

theorem tail_monotone (N : ℕ) (r s : ℝ) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < 1) :
    tail r N ≤ tail s N := by
  have hs0 := hr.trans hrs
  have hsum (u : ℝ) (hu : 0 ≤ u) (hu1 : u < 1) :
      Summable (fun k : ℕ => ((N+k:ℕ):ℝ)^2*u^(N+k)) := by
    have hn : ‖u‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hu] using hu1
    exact ((summable_nat_add_iff N).mpr (summable_pow_mul_geometric_of_norm_lt_one 2 hn)).congr
      (fun k => by rw [Nat.add_comm k N])
  calc
    tail r N = ∑' k:ℕ, ((N+k:ℕ):ℝ)^2*r^(N+k) :=
      (FearlessGeometricMoments.shifted_geom2 r hr (hrs.trans_lt hs) N).symm
    _ ≤ ∑' k:ℕ, ((N+k:ℕ):ℝ)^2*s^(N+k) :=
      Summable.tsum_le_tsum (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (by positivity))
        (hsum r hr (hrs.trans_lt hs)) (hsum s hs0 hs)
    _ = tail s N := FearlessGeometricMoments.shifted_geom2 s hs0 hs N

theorem series_eq (t:ℝ) :
    F t = series (fun k => ((FearlessSquarefreeAnalytic.W 2605).LFunction (k+1):ℝ)) C t := by
  unfold F series q
  apply tsum_congr
  intro k
  rw [← Real.exp_nat_mul]
  congr 1
  congr 1
  push_cast
  ring

theorem F_abs (t:ℝ) (ht:0<t) (hq:q C t≤1/2) : |F t|≤12*q C t := by
  have hr:0≤q C t := (Real.exp_pos _).le
  have hr1:q C t<1 := hq.trans_lt (by norm_num)
  rw [series_eq]
  have h := series_tail _ coefficient_bound hr hr1 0
  simp only [Finset.range_zero,Finset.sum_empty,sub_zero] at h
  change |series _ C t| ≤ tail (q C t) 1 at h
  apply h.trans
  set r := q C t with hrdef
  unfold tail
  norm_num
  have he : r*((1-r)⁻¹+2*r/(1-r)^2+r*(1+r)/(1-r)^3)=r*(1+r)/(1-r)^3 := by
    have hne:1-r≠0 := by linarith
    field_simp [hne]
    ring
  rw [he]
  have hden : 0<(1-r)^3 := by positivity
  apply (div_le_iff₀ hden).2
  have h1: (1/2:ℝ)^3≤(1-r)^3 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have h2: r*(1+r)≤r*(3/2) := mul_le_mul_of_nonneg_left (by linarith) hr
  have h3: 12*r*(1/2:ℝ)^3≤12*r*(1-r)^3 := mul_le_mul_of_nonneg_left h1 (by positivity)
  linarith

theorem tail_bound (T:ℝ) (hT:1≤T) (hq:q C T≤1/2) :
    |∫ t in Ioi T, Real.log t^3*F t| ≤ (1152/C^4)*Real.exp (-(C*T/2)) := by
  let g : ℝ→ℝ := fun t => 12*Real.exp (-(C*T/2))*(t^3*Real.exp (-((C/2)*t)))
  have hI : IntegrableOn (fun t:ℝ => t^3*Real.exp (-((C/2)*t))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s:=3) (p:=1) (b:=C/2)
      (by norm_num) (by norm_num) (by have := Cpos; positivity)
    simpa [Real.rpow_natCast] using h
  have hgI : IntegrableOn g (Ioi 0) := hI.const_mul _
  have hdom (t:ℝ) (ht:t∈Ioi T) : |Real.log t^3*F t|≤g t := by
    have ht1:1≤t := hT.trans ht.le
    have ht0:0<t := by linarith
    have hqt:q C t≤q C T := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.le Cpos.le))
    have hF := F_abs t ht0 (hqt.trans hq)
    have hlog:Real.log t≤t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    rw [abs_mul,abs_of_nonneg (pow_nonneg (Real.log_nonneg ht1) _)]
    calc
      _ ≤ t^3*(12*q C t) := mul_le_mul (pow_le_pow_left₀ (Real.log_nonneg ht1) hlog _) hF (abs_nonneg _) (by positivity)
      _ ≤ g t := by
        have hE : Real.exp (-(C*t)) ≤ Real.exp (-(C*T/2))*Real.exp (-((C/2)*t)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [mul_nonneg Cpos.le (sub_nonneg.mpr ht.le)]
        unfold g q
        nlinarith [mul_le_mul_of_nonneg_left hE (show 0≤12*t^3 by positivity)]
  have hi := (moment_integrable 3).mono_set (Ioi_subset_Ioi (show 0≤T by linarith))
  calc
    _ ≤ ∫ t in Ioi T, |Real.log t^3*F t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f:=fun t=>Real.log t^3*F t) (μ:=volume.restrict (Ioi T))
    _ ≤ ∫ t in Ioi T, g t := setIntegral_mono_on hi.abs (hgI.mono_set (Ioi_subset_Ioi (by linarith))) measurableSet_Ioi hdom
    _ ≤ ∫ t in Ioi (0:ℝ),g t := by
      apply setIntegral_mono_set hgI
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact (by unfold g; have ht0 : 0 < t := ht; positivity : 0≤g t)
      · exact Filter.Eventually.of_forall (fun t ht => Ioi_subset_Ioi (show 0≤T by linarith) ht)
    _ = _ := by
      unfold g
      rw [integral_const_mul]
      have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=4) (r:=C/2) (by norm_num) (by have := Cpos; positivity)
      norm_num [Real.rpow_natCast,show (4:ℝ)=((3:ℕ):ℝ)+1 by norm_num,Real.Gamma_nat_eq_factorial] at h
      rw [h]
      have hc := Cpos.ne'
      field_simp
      ring

#print axioms tail_monotone
#print axioms F_abs
#print axioms tail_bound
end FearlessTail3
