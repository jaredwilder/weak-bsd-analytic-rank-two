import ExpCertificateCore
import Audited2605Scale
import FearlessSeriesBracket
/-!
Full bridge from a rational, finite Taylor certificate at an arbitrary
grid node to a REAL endpoint enclosure of the actual E2605 heat Fourier
base q(t) = exp(-C*t), where C=2*pi/sqrt(32*2605^2).
The 2605 scale bounds are themselves kernel-proved. No decimal simulation
or external symbolic math is trusted by this theorem.
-/
namespace GPT6Strike
open Real FearlessExplicit2605
set_option maxHeartbeats 10000000

private noncomputable def C_lower : ℝ := 4263803/10000000000
private noncomputable def C_upper : ℝ := 4263804/10000000000

/-- The actual E2605 heat scale lies strictly between explicit rationals,
so exponentials can be sandwiched by rational argument evaluations. -/
theorem E2605_real_q_between_rational_scales (t : ℝ) (ht : 0 ≤ t) :
  Real.exp (-(C_upper*t)) ≤ FearlessSeriesBracket.q C t ∧
  FearlessSeriesBracket.q C t ≤ Real.exp (-(C_lower*t)) := by
  obtain ⟨hlo,hhi⟩ := GPT6Audit.E2605_explicit_scale_bounds
  have h1 : -(C_upper*t) ≤ -(C*t) := by
    have ht' := mul_le_mul_of_nonneg_right hhi.le ht
    dsimp [C_upper]
    linarith
  have h2 : -(C*t) ≤ -(C_lower*t) := by
    have ht' := mul_le_mul_of_nonneg_right hlo.le ht
    dsimp [C_lower]
    linarith
  unfold FearlessSeriesBracket.q
  exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩

/-- Fully proved analytic soundness for per-node fixed-point q-brackets.
Only *rational polynomial comparisons* remain to be checked by Lean's
integer arithmetic evaluator. The actual exponential is correctly enclosed. -/
theorem E2605_exp_from_rational_taylor_node
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) (a b : ℝ)
    (ha : 0 ≤ a)
    (hsmallUpper : |-(C_upper*t/((2:ℝ)^k))| ≤ 1)
    (hsmallLower : |-(C_lower*t/((2:ℝ)^k))| ≤ 1)
    (hlo : a ≤ expTaylor34 (-(C_upper*t/((2:ℝ)^k))) - (1/10^37:ℝ))
    (hhi : expTaylor34 (-(C_lower*t/((2:ℝ)^k))) + (1/10^37:ℝ) ≤ b) :
    a^(2^k) ≤ FearlessSeriesBracket.q C t ∧
      FearlessSeriesBracket.q C t ≤ b^(2^k) := by
  have haExp : a ≤ Real.exp (-(C_upper*t/((2:ℝ)^k))) :=
    hlo.trans (exp_neg_taylor34_enclosure _ hsmallUpper).1.le
  have hbExp : Real.exp (-(C_lower*t/((2:ℝ)^k))) ≤ b :=
    (exp_neg_taylor34_enclosure _ hsmallLower).2.le.trans hhi
  have hA := (exp_neg_interval_from_squaring (C_upper*t)
     a (Real.exp (-(C_upper*t/((2:ℝ)^k)))) k ha haExp le_rfl).1
  have hB := (exp_neg_interval_from_squaring (C_lower*t)
     (Real.exp (-(C_lower*t/((2:ℝ)^k)))) b k
       (Real.exp_pos _).le le_rfl hbExp).2
  obtain ⟨hScaleLo,hScaleHi⟩ := E2605_real_q_between_rational_scales t ht
  exact ⟨hA.trans hScaleLo,hScaleHi.trans hB⟩

#print axioms E2605_real_q_between_rational_scales
#print axioms E2605_exp_from_rational_taylor_node
end GPT6Strike
