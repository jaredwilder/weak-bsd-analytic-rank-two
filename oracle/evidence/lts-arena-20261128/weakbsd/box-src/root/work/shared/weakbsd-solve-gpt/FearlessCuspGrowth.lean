import FearlessUniversalCuspBuild
/-! Remove independent cusp-vanishing premise using genuine Euler
coefficient absolute convergence at a real exponent strictly below 2. -/
namespace FearlessCuspGrowth
open Complex UpperHalfPlane Filter Set MeasureTheory Asymptotics
open scoped Topology Manifold ModularForm CongruenceSubgroup
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

theorem exp_rpow_bound (x : ℝ) (hx : 0 < x) :
    x^(7/4:ℝ)*Real.exp (-x) ≤ 2 := by
  by_cases h : x ≤ 1
  · have h1 : x^(7/4:ℝ) ≤ 1 := by
      simpa using Real.rpow_le_rpow hx.le h (by norm_num : 0≤(7/4:ℝ))
    have h2 : Real.exp (-x) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.rpow_nonneg hx.le (7/4:ℝ),Real.exp_pos (-x),
      mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num : (0:ℝ)≤1)]
  · have h1 : x^(7/4:ℝ) ≤ x^2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num)
    have h2 := Real.pow_div_factorial_le_exp x hx.le 2
    norm_num at h2
    have h3 := mul_le_mul_of_nonneg_right (show x^2 ≤ 2*Real.exp x by linarith) (Real.exp_pos (-x)).le
    rw [mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at h3
    exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

noncomputable def absMass (E : WeierstrassCurve ℚ) : ℝ :=
  ∑' n : ℕ, ‖LSeries.term (FearlessUniversalFourier.a E) (7/4:ℂ) n‖

theorem absMass_summable (E : WeierstrassCurve ℚ) :
    Summable (fun n : ℕ => ‖LSeries.term (FearlessUniversalFourier.a E) (7/4:ℂ) n‖) :=
  (BSDResearch.LSeriesSummable_of_three_halves_lt_re E (s:=7/4) (by norm_num)).norm

theorem absMass_nonneg (E : WeierstrassCurve ℚ) : 0 ≤ absMass E :=
  tsum_nonneg fun _ => norm_nonneg _

theorem fourier_growth (E : WeierstrassCurve ℚ) (z : ℍ) :
    ‖FearlessUniversalFourier.fourier E z‖ ≤
      2 * absMass E / (2*Real.pi*z.im)^(7/4:ℝ) := by
  let c : ℝ := 2*Real.pi*z.im
  have hc : 0 < c := by unfold c; positivity
  let q := Function.Periodic.qParam 1 (z:ℂ)
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one (by norm_num) z.im_pos
  have hqeq : ‖q‖ = Real.exp (-c) := by simp [q,c,Function.Periodic.norm_qParam]
  let a := FearlessUniversalFourier.a E
  let b := fun n : ℕ => ‖LSeries.term a (7/4:ℂ) n‖
  have hb : Summable b := absMass_summable E
  have hf := FearlessUniversalFourier.summable_disk E q hq
  have hterm (n:ℕ) : ‖a n*q^n‖ ≤ 2/c^(7/4:ℝ)*b n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [a,FearlessUniversalFourier.a,b,LSeries.term_zero]
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
    have hcn : 0 < c*(n:ℝ) := mul_pos hc hn0
    have h := exp_rpow_bound (c*n) hcn
    rw [Real.mul_rpow hc.le hn0.le] at h
    have hd : 0 < c^(7/4:ℝ)*(n:ℝ)^(7/4:ℝ) := by positivity
    have he := (le_div_iff₀ hd).mpr (by simpa [mul_comm] using h : Real.exp (-(c*n))*(c^(7/4:ℝ)*(n:ℝ)^(7/4:ℝ)) ≤ 2)
    rw [norm_mul,norm_pow,hqeq,← Real.exp_nat_mul]
    have harg : (n:ℝ)*(-c)=-(c*n) := by ring
    rw [harg]
    unfold b
    rw [LSeries.norm_term_eq,if_neg hn.ne']
    norm_num
    calc
      _ ≤ ‖a n‖*(2/(c^(7/4:ℝ)*(n:ℝ)^(7/4:ℝ))) :=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = _ := by ring
  change ‖∑' n:ℕ,a n*q^n‖ ≤ _
  calc
    _ ≤ ∑' n:ℕ,‖a n*q^n‖ := norm_tsum_le_tsum_norm hf.norm
    _ ≤ ∑' n:ℕ,2/c^(7/4:ℝ)*b n := hf.norm.tsum_le_tsum hterm (hb.mul_left _)
    _ = _ := by rw [tsum_mul_left]; change 2/c^(7/4:ℝ)*absMass E = _; ring

#print axioms exp_rpow_bound
#print axioms absMass_summable
#print axioms fourier_growth
end FearlessCuspGrowth
