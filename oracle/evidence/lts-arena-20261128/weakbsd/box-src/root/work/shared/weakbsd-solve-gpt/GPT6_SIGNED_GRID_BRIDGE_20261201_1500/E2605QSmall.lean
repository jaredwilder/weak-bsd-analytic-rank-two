import TailPositiveRational
import Audited2605Scale
/-!
EXACT q(C,t)=exp(-C*t) bound on the actual E2605 canonical
scale C=2*pi/sqrt(32*2605²). For every real t>=200000,
q(C,t)<=1/1000. Uses the kernel-checked original rational C
enclosure and a clean real exp inequality, not a floating estimate.
-/
namespace GPT6SignedBridge

theorem E2605_q_small_far_out (t : ℝ) (ht : 200000 ≤ t) :
    FearlessSeriesBracket.q FearlessExplicit2605.C t ≤ (1/1000:ℝ) := by
  obtain ⟨hl,hu⟩ := GPT6Audit.E2605_explicit_scale_bounds
  have htpos : 0 ≤ t := by linarith
  have hcpos : (0:ℝ) ≤ FearlessExplicit2605.C := by linarith
  have hm1 : (4263803/10000000000:ℝ)*t ≤ FearlessExplicit2605.C*t :=
    mul_le_mul_of_nonneg_right hl.le htpos
  have hm2 : (4263803/10000000000:ℝ)*200000 ≤
      (4263803/10000000000:ℝ)*t :=
    mul_le_mul_of_nonneg_left ht (by norm_num)
  have hc64 : (64:ℝ) ≤ FearlessExplicit2605.C*t := by linarith
  let x : ℝ := FearlessExplicit2605.C*t
  have hx : (64:ℝ) ≤ x := hc64
  have hfirst : 1+x/2 ≤ Real.exp (x/2) := by
    simpa only [add_comm] using Real.add_one_le_exp (x/2)
  have hpos : (0:ℝ) ≤ 1+x/2 := by linarith
  have hsquare : (1+x/2)^2 ≤ (Real.exp (x/2))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hfirst)
      (add_nonneg hpos (Real.exp_pos (x/2)).le)]
  have hlarge : (1000:ℝ) ≤ (1+x/2)^2 := by nlinarith
  have heq : (Real.exp (x/2))^2 = Real.exp x := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hex : (1000:ℝ) ≤ Real.exp x := by linarith
  have hexpos : 0 < Real.exp x := Real.exp_pos x
  have hinv : 1/Real.exp x ≤ (1/1000:ℝ) := by
    apply (div_le_iff₀ hexpos).mpr
    nlinarith
  change Real.exp (-(FearlessExplicit2605.C*t)) ≤ (1/1000:ℝ)
  rw [show FearlessExplicit2605.C*t=x from rfl, Real.exp_neg]
  simpa only [one_div] using hinv

#print axioms E2605_q_small_far_out
end GPT6SignedBridge
