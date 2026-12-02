import FearlessParityMomentHalf
/-! An all-rational-curves analytic order bound from two integrals of
the actual real elliptic heat function, using the peer tail positivity. -/
namespace FearlessUniversalMomentBound
open FearlessUniversalFricke FearlessUniversalCloseV3 FearlessTailMomentDominance
open Complex MeasureTheory Set Filter
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def F (E : WeierstrassCurve ℚ) (c t : ℝ) : ℝ :=
  (heat E c t).re

theorem integrable_moment (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (he : ε≠0) (h : FrickeLaw E c ε) (j:ℕ) :
    IntegrableOn (fun t => Real.log t^j * F E c t) (Ioi 0) := by
  let P := pair E c hc ε he h
  have hr := FearlessJet.jet_rapid P.f (FearlessClaudeJet.pair_rapid P rfl rfl) j
  have hi := mellinConvergent_of_isBigO_rpow (s:=1) hr.1 (hr.2.1 2) (by norm_num) (hr.2.2 0) (by norm_num)
  unfold MellinConvergent at hi
  simp only [sub_self,cpow_zero,one_smul,FearlessJet.jet_power] at hi
  have hp := Complex.reCLM.integrable_comp hi
  change IntegrableOn (fun t => (Real.log t^j • heat E c t).re) (Ioi 0) at hp
  simpa only [Complex.smul_re, F, smul_eq_mul] using hp

theorem moment_re (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (he : ε≠0) (h : FrickeLaw E c ε) (j:ℕ) :
    (moment E c j).re = ∫ t in Ioi (0:ℝ), Real.log t^j * F E c t := by
  let P := pair E c hc ε he h
  have hr := FearlessJet.jet_rapid P.f (FearlessClaudeJet.pair_rapid P rfl rfl) j
  have hi := mellinConvergent_of_isBigO_rpow (s:=1) hr.1 (hr.2.1 2) (by norm_num) (hr.2.2 0) (by norm_num)
  unfold MellinConvergent at hi
  simp only [sub_self,cpow_zero,one_smul,FearlessJet.jet_power] at hi
  have hi' : IntegrableOn (fun t => Real.log t^j • heat E c t) (Ioi 0) := hi
  unfold moment
  change Complex.reCLM (∫ t in Ioi (0:ℝ), Real.log t^j • heat E c t) = _
  rw [← Complex.reCLM.integral_comp_comm hi']
  change (∫ t in Ioi (0:ℝ), (Real.log t^j • heat E c t).re) = _
  simp only [Complex.smul_re, smul_eq_mul,F]

theorem half_moment (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (he : ε≠0) (h : FrickeLaw E c ε) (j : ℕ) (hj : ε=(-1:ℂ)^j) :
    (moment E c j).re = 2*H (F E c) j := by
  rw [moment_re E c hc ε he h j]
  apply FearlessParityMomentHalf.parity_moment_half j (F E c) _ (integrable_moment E c hc ε he h j)
  intro x hx
  have hh := congrArg Complex.re (h x hx)
  rw [hj] at hh
  have hc' : (-1:ℂ)^j * (x:ℂ)^2 = (((-1:ℝ)^j*x^2:ℝ):ℂ) := by push_cast; rfl
  rw [hc',Complex.mul_re] at hh
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
  exact hh

theorem positive_half_of_mass (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (he : ε≠0) (h : FrickeLaw E c ε)
    (T : ℝ) (hT : 1<T) (hct : 64 ≤ c*T) (j:ℕ)
    (hmass : (∫ t in Ioc (1:ℝ) T, |F E c t|) <
      2^j * (∫ t in Ioc (T^2) (T^2+1), F E c t)) :
    0 < H (F E c) j := by
  have hpos (t:ℝ) (ht:T<t) : 0 ≤ F E c t :=
    (GPT6SignedBridge.actual_universal_elliptic_complex_heat_real_strictly_positive E c t hc
      (by linarith) (hct.trans (mul_le_mul_of_nonneg_left ht.le hc.le))).le
  have hI (k:ℕ) : IntegrableOn (fun t => Real.log t^k * F E c t) (Ioi 1) :=
    (integrable_moment E c hc ε he h k).mono_set (Ioi_subset_Ioi (by norm_num))
  exact lt_of_lt_of_le (mul_pos (pow_pos (Real.log_pos hT) _) (sub_pos.mpr hmass))
    (lower_bound (F E c) T hT hpos hI j)

theorem order_upper_of_mass (E : WeierstrassCurve ℚ) (c : ℝ) (hc : 0<c)
    (ε : ℂ) (he : ε≠0) (h : FrickeLaw E c ε)
    (T : ℝ) (hT : 1<T) (hct : 64 ≤ c*T) (j:ℕ) (hj:ε=(-1:ℂ)^j)
    (hmass : (∫ t in Ioc (1:ℝ) T, |F E c t|) <
      2^j * (∫ t in Ioc (T^2) (T^2+1), F E c t)) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
       meromorphicOrderAt L 1=r ∧ r≤j := by
  obtain ⟨L,r,hL,hr,hp,hvan,hne⟩ := fricke_finite_jets E c hc ε he h
  refine ⟨L,r,hL,hr,?_⟩
  by_contra! hlt
  have hz := congrArg Complex.re (hvan j hlt)
  rw [half_moment E c hc ε he h j hj,Complex.zero_re] at hz
  linarith [positive_half_of_mass E c hc ε he h T hT hct j hmass]

#print axioms integrable_moment
#print axioms moment_re
#print axioms half_moment
#print axioms positive_half_of_mass
#print axioms order_upper_of_mass
end FearlessUniversalMomentBound
