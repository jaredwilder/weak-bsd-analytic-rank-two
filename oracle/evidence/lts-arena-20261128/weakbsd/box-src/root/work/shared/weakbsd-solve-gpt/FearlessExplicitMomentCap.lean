import FearlessExplicitUniversalBound
/-! An explicit all-curve rank cap, given the Fricke identity. It makes
no assertion that the cap equals the arithmetic rank. -/
namespace FearlessExplicitMomentCap
open FearlessExplicitUniversalBound FearlessUniversalMomentBound FearlessUniversalFricke
open FearlessUniversalCloseV3 FearlessTailMomentDominance
open Complex MeasureTheory Set Real Filter
open scoped Topology
set_option maxHeartbeats 10000000

noncomputable def capMass (c T:ℝ) : ℝ := (T-1)*(2/(1-Real.exp (-c))^3)
noncomputable def floorMass (c T:ℝ) : ℝ := Real.exp (-(c*(T^2+1)))/2

theorem upper_mass (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) (T:ℝ) (hT:1<T) :
    (∫ t in Ioc (1:ℝ) T, |F E c t|) ≤ capMass c T := by
  let C := 2/(1-Real.exp (-c))^3
  have hi : IntegrableOn (F E c) (Ioc 1 T) := by
    simpa using (integrable_moment E c hc ε he h 0).mono_set
      (show Ioc (1:ℝ) T ⊆ Ioi 0 from fun t ht=>zero_lt_one.trans ht.1)
  have hc' : IntegrableOn (fun _ : ℝ=>C) (Ioc 1 T) :=
    integrableOn_const (by rw [Real.volume_Ioc];simp)
  have hh := setIntegral_mono_on hi.abs hc' measurableSet_Ioc
    (fun t ht=>F_abs_bound E c t hc ht.1.le)
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le),smul_eq_mul] at hh
  exact hh

theorem lower_mass (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) (T:ℝ) (hT:1<T) (hct:64≤c*T) :
    floorMass c T ≤ ∫ t in Ioc (T^2) (T^2+1), F E c t := by
  let B := floorMass c T
  have hTT : T<T^2 := by nlinarith
  have hi : IntegrableOn (F E c) (Ioc (T^2) (T^2+1)) := by
    simpa using (integrable_moment E c hc ε he h 0).mono_set
      (show Ioc (T^2) (T^2+1) ⊆ Ioi 0 from fun t ht=>by
        have ht0 : T^2<t := ht.1
        exact lt_of_le_of_lt (sq_nonneg T) ht0)
  have hb : IntegrableOn (fun _ : ℝ=>B) (Ioc (T^2) (T^2+1)) :=
    integrableOn_const (by rw [Real.volume_Ioc];simp)
  have hh := setIntegral_mono_on hb hi measurableSet_Ioc (fun t ht=>by
    have htT : T<t := hTT.trans ht.1
    have hpos : 0<t := by linarith
    have hct' : 64≤c*t := hct.trans (mul_le_mul_of_nonneg_left htT.le hc.le)
    have hlow := F_lower E c t hc hpos hct'
    have hE : Real.exp (-(c*(T^2+1))) ≤ Real.exp (-(c*t)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left ht.2 hc.le))
    exact (div_le_div_of_nonneg_right hE (by norm_num)).trans hlow)
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤T^2+1-T^2),smul_eq_mul] at hh
  simpa [B] using hh

theorem explicit_cap (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) (T:ℝ) (hT:1<T) (hct:64≤c*T)
    (j:ℕ) (hj:ε=(-1:ℂ)^j) (hcap:capMass c T<2^j*floorMass c T) :
    ∃ (L:ℂ→ℂ) (r:ℕ), HasseWeil.HasAnalyticContinuation E.toAffine L ∧
      meromorphicOrderAt L 1=r ∧ r≤j := by
  apply order_upper_of_mass E c hc ε he h T hT hct j hj
  exact (upper_mass E c hc ε he h T hT).trans_lt
    (hcap.trans_le (mul_le_mul_of_nonneg_left (lower_mass E c hc ε he h T hT hct) (by positivity)))

#print axioms upper_mass
#print axioms lower_mass
#print axioms explicit_cap
end FearlessExplicitMomentCap
