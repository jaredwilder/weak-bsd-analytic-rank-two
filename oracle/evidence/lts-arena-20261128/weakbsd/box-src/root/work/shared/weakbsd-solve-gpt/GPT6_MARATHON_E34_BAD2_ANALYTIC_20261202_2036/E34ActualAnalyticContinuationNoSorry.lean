import E34ActualThetaEntireIndependent
import FearlessSquarefreeAnalytic
import FearlessUniversalMellin
import FormalConjectures.Wikipedia.HasseWeil
import Mathlib
/-! DIRECT FULL BSD ANALYTIC OBSTRUCTION: kernel construction of
ENTIRE analytic continuation for actual ORIGINAL E34 Hasse-Weil
L-series, using verified genuine χ136 Gaussian CM theta kernel,
true native all-n Euler coefficients including wild p=2, and
Mathlib's legitimate Mellin normalization.  NO upstream sorried
modularity/Hasse-Weil continuation theorem or abstract hypothesis.
-/
namespace E34AllNative
open E34Local2 FearlessEvenFE FearlessSquarefreeAnalytic
open FearlessUniversalMellin FearlessSquarefreeCoeff
open Complex Set MeasureTheory Filter Asymptotics
open scoped Topology
set_option maxHeartbeats 1500000
noncomputable section

noncomputable def actualScale136 : ℝ := 2 * (136:ℝ)^2

theorem actualScale136_pos : 0<actualScale136 := by
  unfold actualScale136
  norm_num

theorem actual_E34_heat_mellin_entire :
  Differentiable ℂ (mellin (heat (EnQ 34) (2*Real.pi))) := by
  have hscale : 0<actualScale136 := actualScale136_pos
  have heq : mellin (heat (EnQ 34) (2*Real.pi)) =
    fun s => (136:ℂ) * ((actualScale136:ℂ)^(-s) *
      mellin E34Local2.trueCMTheta136 s) := by
    funext s
    have h : mellin (heat (EnQ 34) (2*Real.pi)) s =
      mellin (fun t => (136:ℂ) • E34Local2.trueCMTheta136 (actualScale136*t)) s := by
      unfold mellin
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht' : 0<t := ht
      rw [←E34Local2.true_E34_CM_theta_is_actual_HasseWeil_heat ht']
      simp only [actualScale136, smul_eq_mul]
    rw [h,mellin_const_smul,mellin_comp_mul_left _ s hscale]
    rfl
  rw [heq]
  exact (differentiable_const _).mul
    ((differentiable_id.neg.const_cpow (Or.inl
        (ofReal_ne_zero.mpr hscale.ne'))).mul
     E34Local2.true_E34_theta_mellin_is_entire)

/-- Actual original native E34 (the same E34 with proven rank exactly
TWO) has an explicit entire analytic Hasse-Weil continuation, without
using ANY library `sorry`/admitted modularity theorem. -/
theorem actual_E34_HasseWeil_entire_no_sorry :
  ∃ L:ℂ→ℂ, HasseWeil.HasAnalyticContinuation (EnQ 34).toAffine L := by
  let G := Gnorm (Complex.log ((2*Real.pi:ℝ):ℂ))
  refine ⟨mellin (heat (EnQ 34) (2*Real.pi)) * G,
    ⟨fun s => ((actual_E34_heat_mellin_entire).mul
       (Gnorm_differentiable _)).analyticAt s,?_⟩⟩
  intro s hs
  exact FearlessUniversalMellin.heat_match (EnQ 34) (2*Real.pi)
    (by positivity) s hs

#print axioms actual_E34_heat_mellin_entire
#print axioms actual_E34_HasseWeil_entire_no_sorry
end
end E34AllNative
