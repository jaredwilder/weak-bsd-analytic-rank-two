import FearlessExplicitMomentCap
/-! Exact eventual positivity and a negative control for the coarse
rank-sized criterion: it cannot serve as a universal rank-zero proof. -/
namespace FearlessMomentCapControls
open FearlessExplicitMomentCap FearlessUniversalMomentBound FearlessUniversalFricke
open FearlessUniversalCloseV3 FearlessTailMomentDominance
open Complex MeasureTheory Set Real Filter
open scoped Topology
set_option maxHeartbeats 10000000

theorem floor_positive (c T:ℝ) : 0<floorMass c T := by
  unfold floorMass
  positivity

theorem eventual_cap (c T:ℝ) :
    ∃ n:ℕ, ∀ j≥n, capMass c T < 2^j*floorMass c T := by
  have hb := floor_positive c T
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (capMass c T/floorMass c T) (by norm_num : (1:ℝ)<2)
  refine ⟨n,fun j hj=>?_⟩
  have hh := (div_lt_iff₀ hb).mp hn
  exact hh.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hb.le)

theorem eventual_positive_moments (E:WeierstrassCurve ℚ) (c:ℝ) (hc:0<c)
    (ε:ℂ) (he:ε≠0) (h:FrickeLaw E c ε) :
    ∃ n:ℕ, ∀ j≥n, ε=(-1:ℂ)^j → 0<(moment E c j).re := by
  let T := max 2 (64/c)
  have hT : 1<T := (by norm_num : (1:ℝ)<2).trans_le (le_max_left _ _)
  have hct : 64≤c*T := by
    have hh := (div_le_iff₀ hc).mp (le_max_right (2:ℝ) (64/c))
    linarith
  obtain ⟨n,hn⟩ := eventual_cap c T
  refine ⟨n,fun j hj hp=>?_⟩
  have hmass := (upper_mass E c hc ε he h T hT).trans_lt
    ((hn j hj).trans_le (mul_le_mul_of_nonneg_left (lower_mass E c hc ε he h T hT hct) (by positivity)))
  rw [half_moment E c hc ε he h j hp]
  exact mul_pos (by norm_num) (positive_half_of_mass E c hc ε he h T hT hct j hmass)

theorem cap_rank_zero_rejected (c T:ℝ) (hc:0<c) (hT:2≤T) :
    ¬ capMass c T < 2^0*floorMass c T := by
  unfold capMass floorMass
  have hq : 0<Real.exp (-c) := Real.exp_pos _
  have hq1 : Real.exp (-c)<1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have hd : 0<1-Real.exp (-c) := by linarith
  have hd1 : (1-Real.exp (-c))^3≤1 := by
    have h := pow_le_pow_left₀ hd.le (show 1-Real.exp (-c)≤1 by linarith) 3
    simpa using h
  have hlarge : 2≤2/(1-Real.exp (-c))^3 := by
    apply (le_div_iff₀ (pow_pos hd 3)).mpr
    linarith
  have hlarge' : 2≤(T-1)*(2/(1-Real.exp (-c))^3) := by
    calc
      _ = 1*2 := by norm_num
      _ ≤ _ := mul_le_mul (by linarith) hlarge (by norm_num) (by linarith)
  have hsmall : Real.exp (-(c*(T^2+1)))≤1 := by
    calc
      _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hc.le (by positivity)))
      _ = 1 := Real.exp_zero
  norm_num
  linarith

#print axioms eventual_cap
#print axioms eventual_positive_moments
#print axioms cap_rank_zero_rejected
end FearlessMomentCapControls
