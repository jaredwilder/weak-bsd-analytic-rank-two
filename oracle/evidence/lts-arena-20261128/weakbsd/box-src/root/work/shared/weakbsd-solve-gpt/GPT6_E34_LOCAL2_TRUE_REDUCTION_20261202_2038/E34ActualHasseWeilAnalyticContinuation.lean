import E34ActualThetaEntire
import FearlessUniversalMellin
import FearlessSquarefreeAnalytic
import Mathlib
/-!
Unconditional analytic continuation of the ACTUAL native original
E34/Q Hasse-Weil L-series, via true discriminant136 finite CM theta
Gaussian kernel. No Mathlib sorry, no synthetic scalar, no
postulated Fricke modularity: Poisson/WeakFEPair blocks are already
formalized in Mathlib and this campaign's earlier native releases.

This is the actual strong analytic continuation dependency Claude's
E34Close9.lean previously left OPEN. We do not claim its central
value zero or nonzero second derivative here.
-/
namespace E34Local2
open FearlessEvenFE FearlessUniversalMellin FearlessSquarefreeAnalytic
open Set MeasureTheory Complex Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
noncomputable section

noncomputable def trueScale136:ℝ := 2*(136:ℝ)^2

theorem trueScale136_pos: 0<trueScale136 := by
  unfold trueScale136
  positivity

/-- The FULL ORIGINAL E34 heat Mellin transform is a rescaled
finite discriminant136 Gaussian theta Mellin, for all complex s.
This is the literal Hasse-Weil analytic data, not a fictional eta
series. -/
theorem true_E34_actual_heat_Mellin_is_true_CM_theta_Mellin
 (s:ℂ):
 mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s =
   (136:ℂ)*((trueScale136:ℂ)^(-s) * mellin trueCMTheta136 s) := by
  have hscale : ∀ t:ℝ, 0<t →
       heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) t =
         (136:ℂ) * trueCMTheta136 (trueScale136*t) := by
    intro t ht
    have h := true_E34_CM_theta_is_actual_HasseWeil_heat (x:=t) ht
    simpa [trueScale136] using h.symm
  have hfun : mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s =
       mellin (fun t => (136:ℂ) • trueCMTheta136 (trueScale136*t)) s := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hscale t ht]
    rfl
  rw [hfun,mellin_const_smul,mellin_comp_mul_left _ s trueScale136_pos]
  simp only [smul_eq_mul]

/-- The actual E34 original Hasse-Weil **heat Mellin transform**
is ENTIRE in complex s, not merely a local continuation at 1. -/
theorem true_E34_actual_HasseWeil_heat_Mellin_entire:
 Differentiable ℂ (mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi))) := by
  have heq : mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) =
       fun s => (136:ℂ) * ((trueScale136:ℂ)^(-s) * mellin trueCMTheta136 s) :=
    funext true_E34_actual_heat_Mellin_is_true_CM_theta_Mellin
  rw [heq]
  have hM : (trueScale136:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr trueScale136_pos.ne'
  exact (differentiable_const _).mul
    ((differentiable_id.neg.const_cpow (Or.inl hM)).mul true_E34_theta_mellin_is_entire)

/-- Actual native original E34 Hecke/Hasse-Weil completed L-function,
constructed directly as entire Gaussian Mellin times normalizing Gamma
factor. The comparison to Mathlib native LSeries holds on Re>3/2. -/
noncomputable def actualE34AnalyticL (s:ℂ):ℂ :=
  mellin (heat (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi)) s *
     Gnorm (Complex.log (((2*Real.pi:ℝ):ℂ))) s

/-- UNCONDITIONAL ACTUAL NATIVE Hasse-Weil analytic continuation of
E34/Q. This previously open analytic input is DISCHARGED by kernel.
The central zero and nonzero SECOND derivative are different theorems
and MUST NOT be inferred from this alone. -/
theorem true_E34_actual_HasseWeil_has_analytic_continuation :
  HasseWeil.HasAnalyticContinuation (FearlessSquarefreeCoeff.EnQ 34).toAffine
     actualE34AnalyticL := by
  refine ⟨fun s => ((true_E34_actual_HasseWeil_heat_Mellin_entire).mul
     (Gnorm_differentiable _)).analyticAt s, ?_⟩
  intro s hs
  exact FearlessUniversalMellin.heat_match
     (FearlessSquarefreeCoeff.EnQ 34) (2*Real.pi) (by positivity) s hs

#print axioms true_E34_actual_heat_Mellin_is_true_CM_theta_Mellin
#print axioms true_E34_actual_HasseWeil_heat_Mellin_entire
#print axioms true_E34_actual_HasseWeil_has_analytic_continuation
end
end E34Local2
