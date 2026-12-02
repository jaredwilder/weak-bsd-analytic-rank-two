import Twist80755Order
import FearlessUniversalMomentBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Exact central half-moment from a single absolutely convergent CM series. -/
namespace GPT62AuxTwist
open FearlessSquarefreeAnalytic MeasureTheory Set Real
noncomputable def a (k : ℕ) : ℝ := ((W 80755).LFunction (k+1):ℝ)
noncomputable def b (k : ℕ) : ℝ := C*(k+1)
theorem bpos (k : ℕ) : 0 < b k := by unfold b; positivity [Cpos]
theorem abound (k : ℕ) : |a k| ≤ ((k:ℝ)+1)^2 := by
  unfold a
  have h := FearlessGlobal.elliptic_coefficient_bound (W 80755) (k+1)
  push_cast at h
  exact h
theorem integrate_exp (k : ℕ) :
    (∫ t in Ioi (1:ℝ), Real.exp (-(b k*t))) = Real.exp (-(b k))/b k := by
  have h := integral_exp_mul_Ioi (a := -b k) (neg_neg_of_pos (bpos k)) 1
  simpa [neg_mul] using h
theorem abs_integral (k : ℕ) :
    (∫ t in Ioi (1:ℝ), ‖a k*Real.exp (-(b k*t))‖) = |a k| *Real.exp (-(b k))/b k := by
  simp_rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul,integrate_exp]
  ring
theorem weighted_series_summable : Summable (fun k : ℕ => |a k| *Real.exp (-(b k))/b k) := by
  let q := Real.exp (-C)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos Cpos)
  have hs : Summable (fun k : ℕ => (k:ℝ)*q^k) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (by rwa [Real.norm_of_nonneg hq])
  have hg : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one hq hq1
  have hmaj : Summable (fun k : ℕ => (((k:ℝ)+1)*q^k)*(q/C)) := by
    apply Summable.mul_right
    simpa only [add_mul,one_mul] using hs.add hg
  apply hmaj.of_nonneg_of_le
  · intro k; positivity [bpos k]
  · intro k
    have h := abound k
    have he : Real.exp (-(b k)) = q^(k+1) := by
      unfold b
      rw [show -(C*((k:ℝ)+1)) = (k+1:ℕ)*(-C) by push_cast; ring,Real.exp_nat_mul]
    rw [he,pow_succ]
    apply (div_le_iff₀ (bpos k)).mpr
    unfold b
    have hh := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ q^k*q)
    convert hh using 1
    field_simp [Cpos.ne']
theorem half_integral_series :
    (∫ t in Ioi (1:ℝ), F t) = ∑' k : ℕ, a k*Real.exp (-(b k))/b k := by
  have hi (k : ℕ) : IntegrableOn (fun t : ℝ => a k * Real.exp (-(b k*t))) (Ioi 1) := by
    unfold IntegrableOn
    apply Integrable.const_mul
    have hh := integrableOn_exp_mul_Ioi (a := -b k) (neg_neg_of_pos (bpos k)) 1
    unfold IntegrableOn at hh
    simpa only [neg_mul] using hh
  have hsum : Summable (fun k : ℕ => ∫ t in Ioi (1:ℝ), ‖a k*Real.exp (-(b k*t))‖) := by
    simpa only [abs_integral] using weighted_series_summable
  have h := integral_tsum_of_summable_integral_norm hi hsum
  change (∫ t in Ioi (1:ℝ), ∑' k : ℕ, a k * Real.exp (-(b k*t))) = _
  rw [← h]
  apply tsum_congr
  intro k
  rw [integral_const_mul,integrate_exp]
  ring
theorem central_order_zero_of_series_pos
    (hpos : 0 < ∑' k : ℕ, a k*Real.exp (-(b k))/b k) :
    ∃ L : ℂ→ℂ, HasseWeil.HasAnalyticContinuation (W 80755).toAffine L ∧
      meromorphicOrderAt L 1 = 0 := by
  obtain ⟨L,r,hL,hr,_,hvan,_⟩ := even_analytic_order
  have hm := FearlessUniversalMomentBound.half_moment (W 80755) C Cpos
    1 (by norm_num) actual_fricke 0 (by norm_num)
  have he : FearlessUniversalMomentBound.F (W 80755) C = F := by
    funext t
    unfold FearlessUniversalMomentBound.F
    change (FearlessUniversalMellin.heat (W 80755) C t).re = F t
    rw [heat_eq]
    simp
  rw [he] at hm
  simp only [FearlessTailMomentDominance.H,pow_zero,one_mul,half_integral_series] at hm
  have hr0 : r=0 := by
    by_contra hn
    have hz := congrArg Complex.re (hvan 0 (Nat.pos_of_ne_zero hn))
    rw [Complex.zero_re,hm] at hz
    linarith
  exact ⟨L,hL,by simpa [hr0] using hr⟩
#print axioms half_integral_series
#print axioms central_order_zero_of_series_pos
end GPT62AuxTwist
