import E13D
import FearlessGlobal
import FearlessHigherJet
/-! Uniform Mellin normalization for the actual rational elliptic Euler series.
Uses the audited absolute convergence and coefficient bound. -/
namespace FearlessUniversalMellin
open Complex Set MeasureTheory Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 1000000

noncomputable def heat (W : WeierstrassCurve ℚ) (c t : ℝ) : ℂ :=
  ∑' k : ℕ, (W.LFunction (k+1) : ℂ) * (Real.exp (-(c * (k+1) * t)) : ℂ)

theorem heat_hasSum (W : WeierstrassCurve ℚ) (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    HasSum (fun k : ℕ => (W.LFunction (k+1) : ℂ) * (Real.exp (-(c * (k+1) * t)) : ℂ)) (heat W c t) := by
  apply Summable.hasSum
  set r := Real.exp (-(c*t)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr (mul_pos hc ht))
  have hrn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg hr0] using hr1
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hrn
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  have h0 := summable_geometric_of_lt_one hr0 hr1
  have hS : Summable (fun k : ℕ => ((k:ℝ)+1)^2 * r^k) := by
    refine ((h2.add (h1.mul_left 2)).add h0).congr (fun k => ?_)
    simp only [pow_one]
    ring
  apply Summable.of_norm
  refine hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Complex.norm_intCast]
  have hb := FearlessGlobal.elliptic_coefficient_bound W (k+1)
  push_cast at hb
  have he : Real.exp (-(c * (k+1) * t)) ≤ r^k := by
    rw [hr,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_pos hc ht]
  exact mul_le_mul hb he (Real.exp_pos _).le (by positivity)

theorem heat_mellin (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c) (s : ℂ)
    (hs : 3/2 < s.re) :
    mellin (heat W c) s = Complex.Gamma s / (c:ℂ)^s * W.toAffine.LSeries s := by
  have hL : LSeriesSummable (fun n : ℕ => (W.LFunction n : ℂ)) s :=
    BSDResearch.LSeriesSummable_of_three_halves_lt_re W hs
  have hn := hL.norm
  have hn' := (summable_nat_add_iff 1).2 hn
  have hS : Summable (fun k : ℕ => ‖(W.LFunction (k+1) : ℂ)‖ / (c*((k:ℝ)+1))^s.re) := by
    refine (hn'.mul_left ((c^s.re)⁻¹)).congr (fun k => ?_)
    rw [LSeries.norm_term_eq, if_neg (by omega),Real.mul_rpow hc.le (by positivity)]
    push_cast
    ring
  have h := hasSum_mellin (a := fun k : ℕ => (W.LFunction (k+1) : ℂ))
    (p := fun k : ℕ => c*((k:ℝ)+1)) (F := heat W c)
    (fun k => Or.inr (by positivity)) (show 0 < s.re by linarith)
    (fun t ht => by simpa using heat_hasSum W c t hc ht) hS
  rw [← h.tsum_eq]
  have hshift := hL.tsum_eq_zero_add
  rw [LSeries.term_zero,zero_add] at hshift
  change _ = _ * (∑' n : ℕ, LSeries.term (fun n => (W.LFunction n : ℂ)) s n)
  rw [hshift,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [LSeries.term_of_ne_zero (by omega : k+1 ≠ 0),Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg hc.le (by positivity)]
  push_cast
  ring

theorem heat_match (W : WeierstrassCurve ℚ) (c : ℝ) (hc : 0 < c) (s : ℂ)
    (hs : 3/2 < s.re) :
    mellin (heat W c) s * Gnorm (Complex.log (c:ℂ)) s = W.toAffine.LSeries s := by
  rw [heat_mellin W c hc s hs]
  have hcn : (c:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hg : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (c:ℂ)^s ≠ 0 := by rw [Complex.cpow_def_of_ne_zero hcn]; exact Complex.exp_ne_zero _
  unfold Gnorm
  rw [← Complex.cpow_def_of_ne_zero hcn]
  field_simp

#print axioms heat_hasSum
#print axioms heat_mellin
#print axioms heat_match
end FearlessUniversalMellin
