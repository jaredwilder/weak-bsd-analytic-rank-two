import GapDConv1
import Mathlib
/-! Native elliptic q-series: subquadratic growth from the actual absolute
Dirichlet convergence, not an unjustified quadratic coefficient estimate. -/
namespace BSDNative
open Complex UpperHalfPlane Filter
open scoped Topology MatrixGroups ModularForm
set_option maxHeartbeats 6000000
noncomputable def F (E : WeierstrassCurve ℚ) (z : UpperHalfPlane) : ℂ :=
  ∑' n : ℕ, LFc E n * (Function.Periodic.qParam 1 (z:ℂ))^n

theorem a_zero (E : WeierstrassCurve ℚ) : LFc E 0 = 0 := by simp [LFc]

theorem weighted_summable (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    Summable (fun n : ℕ => ‖LFc E n‖ / (n:ℝ)^(7/4:ℝ)) := by
  have h := (LFc_summable E (7/4:ℂ) (by norm_num)).norm
  refine h.congr (fun n => ?_)
  rw [LSeries.norm_term_eq]
  have hRe : (7/4:ℂ).re = (7/4:ℝ) := by norm_num
  rw [hRe]
  by_cases hn : n = 0
  · subst n; simp [a_zero]
  · simp [hn]

theorem exp_weight (x : ℝ) (hx : 0 < x) :
    x^(7/4:ℝ) * Real.exp (-x) ≤ 2 := by
  have he := Real.exp_pos x
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ he]
  by_cases h : x ≤ 1
  · have h1 := Real.rpow_le_one hx.le h (by norm_num : (0:ℝ) ≤ 7/4)
    have h2 := Real.one_le_exp hx.le
    linarith
  · have h1 := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) (by norm_num : (7/4:ℝ) ≤ 2)
    rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast] at h1
    have h2 := Real.pow_div_factorial_le_exp x hx.le 2
    norm_num at h2
    linarith

theorem norm_q (z : UpperHalfPlane) :
    ‖Function.Periodic.qParam 1 (z:ℂ)‖ = Real.exp (-(2*Real.pi*z.im)) := by
  rw [Function.Periodic.norm_qParam]
  simp [UpperHalfPlane.coe_im]

theorem term_bound (E : WeierstrassCurve ℚ) (z : UpperHalfPlane) (n : ℕ) :
    ‖LFc E n * (Function.Periodic.qParam 1 (z:ℂ))^n‖ ≤
    (2 / z.im^(7/4:ℝ)) * (‖LFc E n‖ / (n:ℝ)^(7/4:ℝ)) := by
  by_cases hn : n = 0
  · subst n; simp [a_zero]
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hy := z.im_pos
  have hpi : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have hx : 0 < (n:ℝ)*z.im := mul_pos hn0 hy
  have h := exp_weight _ hx
  rw [Real.mul_rpow hn0.le hy.le] at h
  have he : Real.exp (-(2*Real.pi*z.im))^n ≤ Real.exp (-(n*z.im)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (mul_nonneg hn0.le hy.le)]
  rw [norm_mul,norm_pow,norm_q]
  have hnP := Real.rpow_pos_of_pos hn0 (7/4:ℝ)
  have hyP := Real.rpow_pos_of_pos hy (7/4:ℝ)
  calc
    _ ≤ ‖LFc E n‖ * Real.exp (-(n*z.im)) := mul_le_mul_of_nonneg_left he (norm_nonneg _)
    _ ≤ (2 / z.im^(7/4:ℝ)) * (‖LFc E n‖ / (n:ℝ)^(7/4:ℝ)) := by
      have hh : Real.exp (-(n*z.im)) ≤ 2 / ((n:ℝ)^(7/4:ℝ)*z.im^(7/4:ℝ)) :=
        (le_div_iff₀ (mul_pos hnP hyP)).mpr (by simpa [mul_comm,mul_left_comm,mul_assoc] using h)
      have := mul_le_mul_of_nonneg_left hh (norm_nonneg (LFc E n))
      calc
        _ ≤ _ := this
        _ = _ := by ring

theorem q_summable (E : WeierstrassCurve ℚ) [E.IsElliptic] (z : UpperHalfPlane) :
    Summable (fun n : ℕ => LFc E n * (Function.Periodic.qParam 1 (z:ℂ))^n) :=
  Summable.of_norm_bounded ((weighted_summable E).mul_left (2 / z.im^(7/4:ℝ))) (term_bound E z)

theorem subquadratic_growth (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : UpperHalfPlane, ‖F E z‖ ≤ M / z.im^(7/4:ℝ) := by
  let a := fun n : ℕ => ‖LFc E n‖ / (n:ℝ)^(7/4:ℝ)
  refine ⟨2*(∑' n, a n), by positivity, fun z => ?_⟩
  have hs := (weighted_summable E).mul_left (2 / z.im^(7/4:ℝ))
  have hs' := Summable.of_nonneg_of_le (fun n => norm_nonneg (LFc E n * (Function.Periodic.qParam 1 (z:ℂ))^n)) (term_bound E z) hs
  unfold F
  calc
    _ ≤ ∑' n, ‖LFc E n * (Function.Periodic.qParam 1 (z:ℂ))^n‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ ∑' n, (2 / z.im^(7/4:ℝ))*a n := hs'.tsum_le_tsum (term_bound E z) hs
    _ = _ := by rw [tsum_mul_left]; ring
#print axioms weighted_summable
#print axioms subquadratic_growth
end BSDNative
