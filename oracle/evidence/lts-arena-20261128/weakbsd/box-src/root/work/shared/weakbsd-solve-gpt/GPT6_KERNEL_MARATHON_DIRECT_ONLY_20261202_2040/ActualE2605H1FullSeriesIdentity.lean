import ActualE2605H1ExactFourierTail
import FearlessExplicitClose
import Mathlib
/-! ON THE ORIGINAL E2605 DERIVATIVE: a fully exact equality between
the true H1 central moment and its infinite absolutely integrable
Hasse-Weil Fourier coefficient term-integral sum, with no numerical
cutoff and no assumed Gross-Zagier theorem. This is a prerequisite
for fully certified finite truncations of the TRUE final target. -/
namespace ExactE2605H1Tail
open Real Set MeasureTheory FearlessSquarefreeAnalytic
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable def a (k:ℕ):ℝ := ((W 2605).LFunction (k+1):ℝ)
noncomputable def term (k:ℕ)(t:ℝ):ℝ :=
    a k*(Real.log t*Real.exp (-(FearlessExplicit2605.C*((k+1:ℕ):ℝ)*t)))

theorem term_integral (k:ℕ):
  (∫ t in Ioi (1:ℝ), term k t)=a k*coefficientIntegral k := by
  unfold term coefficientIntegral
  rw [integral_const_mul]

theorem term_integrable (k:ℕ):IntegrableOn (term k) (Ioi (1:ℝ)) := by
  let C:=FearlessExplicit2605.C
  let b:=C*((k+1:ℕ):ℝ)
  have hb:0<b:=mul_pos FearlessExplicit2605.Cpos (by positivity)
  have hbg:0<b/10:=by positivity
  have hdom : IntegrableOn (fun t:ℝ => (|a k| * Real.exp (-(9*b/10))) *
      (t * Real.exp (-((b/10)*t)))) (Ioi 0) :=
        (weighted_exp_integrable hbg).const_mul (|a k| * Real.exp (-(9*b/10)))
  have hs : (Ioi (1:ℝ)) ⊆ Ioi 0 := by
    intro t ht
    exact lt_trans (by norm_num : (0:ℝ)<1) ht
  have hd := hdom.mono_set hs
  apply Integrable.mono' hd ?_ ?_
  · apply (show Measurable (term k) from by
       unfold term
       fun_prop).aestronglyMeasurable
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    apply ae_of_all _
    intro t ht
    have hbnd := logexp_le hb ht
    have hpos : 0≤Real.log t*Real.exp (-(b*t)) :=
      mul_nonneg (Real.log_nonneg ht.le) (Real.exp_pos _).le
    change |(a k) * (Real.log t * Real.exp (-(b*t)))| ≤ _
    rw [abs_mul,abs_of_nonneg hpos]
    have hh := mul_le_mul_of_nonneg_left hbnd (abs_nonneg (a k))
    simpa [C,b,mul_assoc,mul_left_comm,mul_comm] using hh

theorem term_norm_integral (k:ℕ):
  (∫ t in Ioi (1:ℝ), ‖term k t‖) = |a k| *coefficientIntegral k := by
  have hpoint (t:ℝ) (ht:t∈Ioi (1:ℝ)):
    ‖term k t‖=|a k| *(Real.log t * Real.exp (-(FearlessExplicit2605.C*((k+1:ℕ):ℝ)*t))) := by
    have hh:0≤Real.log t*Real.exp (-(FearlessExplicit2605.C*((k+1:ℕ):ℝ)*t)) :=
      mul_nonneg (Real.log_nonneg ht.le) (Real.exp_pos _).le
    simp only [term,Real.norm_eq_abs,abs_mul,abs_of_nonneg hh]
  calc
   (∫ t in Ioi (1:ℝ), ‖term k t‖) =
       ∫ t in Ioi (1:ℝ), |a k| *
          (Real.log t*Real.exp (-(FearlessExplicit2605.C*((k+1:ℕ):ℝ)*t))) := by
            apply setIntegral_congr_fun measurableSet_Ioi hpoint
   _ = |a k| * coefficientIntegral k := by
         rw [integral_const_mul]
         rfl

private theorem term_norm_bound (k:ℕ):
 |a k| *coefficientIntegral k ≤
   (100/FearlessExplicit2605.C^2)*geometricRatio^(k+1) := by
  let C := FearlessExplicit2605.C
  let q := geometricRatio
  have hC:0<C:=FearlessExplicit2605.Cpos
  have hn0:(0:ℝ)<((k+1:ℕ):ℝ):=by positivity
  have ha := FearlessExplicit2605.coefficient_bound k
  have ha':|a k|≤(((k+1:ℕ):ℝ))^2:=by
    dsimp [a]
    simpa [Nat.cast_add] using ha
  have hpb := coefficientIntegral_bound k
  have hpi := coefficientIntegral_nonneg k
  calc
    |a k| *coefficientIntegral k ≤
       ((k+1:ℕ):ℝ)^2 *
           (100*q^(k+1)/(C*((k+1:ℕ):ℝ))^2) := by
            apply mul_le_mul ha'
            · simpa only [q,C,geometricRatio] using hpb
            · exact hpi
            · positivity
    _ = (100/C^2)*q^(k+1) := by
         field_simp
    _ = _ :=rfl

theorem terms_norm_integrals_summable :
  Summable (fun k:ℕ => ∫ t in Ioi (1:ℝ), ‖term k t‖) := by
  let q:=geometricRatio
  let C:=FearlessExplicit2605.C
  have hq0:0≤q:=geometricRatio_nonneg
  have hq1:q<1:=geometricRatio_lt_one
  have hs : Summable (fun k:ℕ => (100/C^2)*q^(k+1)) := by
    have hb := (summable_geometric_of_lt_one hq0 hq1).mul_left ((100/C^2)*q)
    apply hb.congr
    intro k
    rw [pow_succ]
    ring
  apply hs.of_nonneg_of_le
  · intro k
    exact setIntegral_nonneg measurableSet_Ioi (fun t ht => norm_nonneg (term k t))
  · intro k
    rw [term_norm_integral]
    exact term_norm_bound k

/-- EXACT TRUE E2605 FIRST DERIVATIVE HEAT MOMENT equals the infinite
term-by-term integration of the GENUINE Hasse-Weil L coefficients.
Not a surrogate and NOT a vanishing assertion. -/
theorem true_E2605_first_moment_equals_integrated_coefficient_series:
  FearlessExplicitClose.H 1 =
     ∑' k:ℕ,a k*coefficientIntegral k := by
  unfold FearlessExplicitClose.H
  simp only [pow_one]
  have hsum := integral_tsum_of_summable_integral_norm
    (F:=term) (fun k => (term_integrable k).integrable)
    terms_norm_integrals_summable
  have hsF (t:ℝ):
    Real.log t*FearlessExplicit2605.F t = ∑'k:ℕ,term k t := by
    unfold FearlessExplicit2605.F
    calc
      Real.log t * (∑' k:ℕ,
          (((W 2605).LFunction (k+1):ℝ) *
             Real.exp (-(FearlessExplicit2605.C * (↑k+1) *t)))) =
          ∑' k:ℕ, Real.log t *
               (((W 2605).LFunction (k+1):ℝ) *
                  Real.exp (-(FearlessExplicit2605.C * (↑k+1) *t))) := (tsum_mul_left).symm
      _ = ∑'k:ℕ, term k t := by
        apply tsum_congr
        intro k
        dsimp [term,a]
        push_cast
        ring
  simp_rw [hsF]
  rw [←hsum]
  apply tsum_congr
  intro k
  exact term_integral k

#print axioms true_E2605_first_moment_equals_integrated_coefficient_series
end ExactE2605H1Tail
